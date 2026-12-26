import Arche.Lessons.Astra.AbelianSmithNormalForm2.Aligned
import Arche.Lessons.Astra.AbelianSmithNormalForm2.Kernel

namespace Arche.Lessons.Astra.AbelianSmithNormalForm2.Extremal

open Module Aligned

variable {F X : Type*} [AddCommGroup F] [AddCommGroup X] {n : ℕ}

/-- Minimising positive values over all pairs (map, element) simultaneously
chooses the least positive image generator. The two Bézout combinations
below vary the map with the element fixed, then the element with the map fixed. -/
private theorem least (b : Basis (Fin n) ℤ F) (N : Submodule ℤ F) (hn : N ≠ ⊥) :
    ∃ (d : ℕ) (f : F →ₗ[ℤ] ℤ) (y : F), 0 < d ∧ f y = 1 ∧ (d : ℤ) • y ∈ N ∧
      ∀ g : F →ₗ[ℤ] ℤ, g y = 1 → ∀ z ∈ N, (d : ℤ) ∣ g z := by
  classical
  let P (t : ℕ) := 0 < t ∧ ∃ (f : F →ₗ[ℤ] ℤ) (x : F), x ∈ N ∧ f x = t
  have ex : ∃ t, P t := by
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    obtain ⟨i,hi⟩ := not_forall.mp (mt b.forall_coord_eq_zero_iff.mp nx)
    exact ⟨(b.coord i x).natAbs,Int.natAbs_pos.mpr hi,(b.coord i x).sign • b.coord i,x,hx,
      Int.sign_mul_self_eq_natAbs _⟩
  let d := Nat.find ex
  obtain ⟨hd,f,x,hx,fx⟩ : P d := Nat.find_spec ex
  have pos : 0 < (d : ℤ) := by exact_mod_cast hd
  have minimal (v : ℤ) (h : ∃ (g : F →ₗ[ℤ] ℤ) (u : F), u ∈ N ∧
      g u = (Int.gcd d v : ℤ)) : (d : ℤ) ∣ v := by
    have le : d ≤ Int.gcd d v := Nat.find_min' ex
      ⟨Int.gcd_pos_of_ne_zero_left _ pos.ne',h⟩
    have rev : (Int.gcd d v : ℤ) ≤ d := Int.le_of_dvd pos (Int.gcd_dvd_left _ _)
    have e : Int.gcd d v = d := by omega
    simpa [e] using Int.gcd_dvd_right (d : ℤ) v
  have div (g : F →ₗ[ℤ] ℤ) : (d : ℤ) ∣ g x := by
    apply minimal
    refine ⟨Int.gcdA d (g x) • f + Int.gcdB d (g x) • g, x, hx, ?_⟩
    rw [Int.gcd_eq_gcd_ab]
    simp [fx,mul_comm]
  choose c hc using fun i => div (b.coord i)
  let y := ∑ i, c i • b i
  have split : (d : ℤ) • y = x := by
    unfold y
    rw [Finset.smul_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [← mul_smul, ← hc]; rfl).trans (b.sum_repr x)
  have fy : f y = 1 := by
    apply mul_left_cancel₀ pos.ne'
    change (d : ℤ) • f y = _
    rw [← map_smul,split,fx,mul_one]
  refine ⟨d,f,y,hd,fy,by rwa [split],?_⟩
  intro g gy z hz
  have gx : g x = d := by rw [← split,map_smul,gy,smul_eq_mul,mul_one]
  apply minimal
  refine ⟨g,Int.gcdA d (g z) • x + Int.gcdB d (g z) • z,
    N.add_mem (N.smul_mem _ hx) (N.smul_mem _ hz),?_⟩
  rw [Int.gcd_eq_gcd_ab]
  simp [gx,mul_comm]

/-- Prepend an element generating the image, using the kernel basis. -/
private theorem prepend (f : F →ₗ[ℤ] ℤ) (y : F) (hy : f y ≠ 0)
    (div : ∀ z, f y ∣ f z) (b : Basis (Fin n) ℤ (LinearMap.ker f)) :
    ∃ B : Basis (Fin (n+1)) ℤ F, B 0 = y ∧ ∀ i, B i.succ = (b i).val := by
  have li (c : ℤ) (x : F) (hx : x ∈ LinearMap.ker f) (h : c • y + x = 0) : c = 0 := by
    simpa [LinearMap.mem_ker.mp hx,hy] using congrArg f h
  have sp (x : F) : ∃ c : ℤ, x + c • y ∈ LinearMap.ker f := by
    obtain ⟨r,hr⟩ := div x
    exact ⟨-r, by simp [hr,mul_comm]⟩
  exact ⟨Basis.mkFinCons y b li sp, by simp, by simp⟩

/-- Induct on the ambient rank. L is the inclusion of the subgroup,
then its restriction to the two kernels at each induction step. -/
theorem align (b : Basis (Fin n) ℤ F) (L : X →ₗ[ℤ] F) (inj : Function.Injective L) :
    ∃ (k : ℕ) (h : k ≤ n) (d : Fin k → ℕ), (∀ i, 0 < d i) ∧
      (∀ i j, i ≤ j → d i ∣ d j) ∧ ∃ (B : Basis (Fin n) ℤ F) (C : Basis (Fin k) ℤ X),
        ∀ i, L (C i) = (d i : ℤ) • B (Fin.castLE h i) := by
  induction n using Nat.strong_induction_on generalizing F X with
  | ind n ih =>
    by_cases zero : LinearMap.range L = ⊥
    · have hL := LinearMap.range_eq_bot.mp zero
      let : Subsingleton X := ⟨fun x y => inj (by simp [hL])⟩
      exact ⟨0,Nat.zero_le _,Fin.elim0,by simp,by simp,b,Basis.empty _,by simp⟩
    obtain ⟨a,f,y,ha,fy,⟨x,hx⟩,force⟩ := least b _ zero
    let p := f.comp L
    have px : p x = a := by simp [p,hx,fy]
    have extY := fun {k} (D : Basis (Fin k) ℤ (LinearMap.ker f)) =>
      prepend f y (by simp [fy]) (by simp [fy]) D
    have extX := fun {k} (D : Basis (Fin k) ℤ (LinearMap.ker p)) =>
      prepend p x (by simp [px,ha.ne']) (fun z => by rw [px]; exact force f fy _ ⟨z,rfl⟩) D
    let T : LinearMap.ker p →ₗ[ℤ] LinearMap.ker f :=
      (L.comp (LinearMap.ker p).subtype).codRestrict _ (fun z => z.property)
    have ti : Function.Injective T := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
    obtain ⟨k,⟨D⟩⟩ : ∃ k : ℕ, Nonempty (Basis (Fin k) ℤ (LinearMap.ker f)) :=
      ⟨n-1,Kernel.kernelBasis b f y fy⟩
    obtain ⟨E,_,_⟩ := extY D
    have nk : n = k + 1 := by
      simpa using (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis E)
    obtain ⟨r,h,d,pos,chain,B,C,diag⟩ := ih k (by omega) D T ti
    subst n
    obtain ⟨U,u0,us⟩ := extY B
    obtain ⟨V,v0,vs⟩ := extX C
    have first (i : Fin r) : a ∣ d i := by
      let g := U.coord 0 + U.coord (Fin.castLE h i).succ
      have gy : g y = 1 := by simp [g, ← u0, Basis.coord_apply]
      have hd : L (C i).val = (d i : ℤ) • U (Fin.castLE h i).succ := by
        rw [us]
        exact congrArg Subtype.val (diag i)
      have dg := force g gy _ ⟨(C i).val,rfl⟩
      rw [hd, map_smul] at dg
      have dz : (a : ℤ) ∣ (d i : ℤ) := by simpa [g, Basis.coord_apply] using dg
      exact_mod_cast dz
    refine ⟨r+1,Nat.succ_le_succ h,Fin.cons a d,?_,?_,U,V,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => simpa using pos i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [first]
      exact chain _ _
    · intro i
      cases i using Fin.cases with
      | zero => simpa [v0,u0] using hx
      | succ i =>
        rw [vs, Fin.cons_succ]
        change L _ = (d i : ℤ) • U (Fin.castLE h i).succ
        rw [us]
        exact congrArg Subtype.val (diag i)

theorem certificate (b : Basis (Fin n) ℤ F) (H : AddSubgroup F) : Result n H := by
  obtain ⟨k,h,d,pos,chain,B,C,diag⟩ :=
    align b H.toIntSubmodule.subtype H.toIntSubmodule.subtype_injective
  exact finish (h := h) (d := d) ⟨pos,chain,B,C,diag⟩

end Arche.Lessons.Astra.AbelianSmithNormalForm2.Extremal
