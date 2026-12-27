import Arche.Lessons.Astra.AbelianDivisible2.Chain
import Arche.Lessons.Astra.AbelianDivisible2.Killed
import Arche.Lessons.Astra.AbelianDivisible1.Extension

noncomputable section
namespace Arche.Lessons.Astra.AbelianDivisible2.Socle
open Arche.Lessons.Astra.AbelianDivisible1
open Shared Prufer Chain Killed AddSubgroup

universe u
variable {A : Type u} [AddCommGroup A] {p : ℕ} [hp : Fact p.Prime] {I : Type*}
variable (B : Module.Basis I (ZMod p) (S p A)) (c : I → ℕ → A)
    (r : ∀ i, Roots p (c i)) (first : ∀ i, c i 0 = (B i).val)

lemma chains (ha : Divisible A) : ∃ t : I → ℕ → A, (∀ i, Roots p (t i)) ∧
    ∀ i, t i 0 = (B i).val := by
  choose t ht h using fun i => choose_roots hp.out ha (B i).val
    (fun e => B.ne_zero i (Subtype.ext e)) (B i).2
  exact ⟨t,ht,h⟩

include r first in
lemma direct (hA : ∀ x : A, ∃ n : ℕ, addOrderOf x = p^n) (s : Finset I)
    (x : I → A) (hx : ∀ i ∈ s, x i ∈ C (c i)) (hs : ∑ i ∈ s, x i = 0) :
    ∀ i ∈ s, x i = 0 := by
  classical
  intro j hj
  by_contra ne
  choose n hn using fun i => hA (x i)
  obtain ⟨l,hl,mx⟩ := s.exists_max_image n ⟨j,hj⟩
  have pos : n l ≠ 0 := fun e => ne (AddMonoid.addOrderOf_eq_one_iff.mp
    (by rw [hn,show n j = 0 by have := mx j hj; omega,pow_zero]))
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero pos
  change n l = m+1 at hm
  let z := fun i => p^m • x i
  have hz (i) (hi : i ∈ s) : ∃ a : ℤ, a • (B i).val = z i := by
    have zero : p • z i = 0 := by
      rw [show z i = p^m • x i from rfl,← mul_smul,← pow_succ',← hm]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hn]; exact pow_dvd_pow p (mx i hi))
    rw [← first,← mem_zmultiples_iff,← killed_part hp.out (r i)]
    exact ⟨(C (c i)).nsmul_mem (hx i hi) _,zero⟩
  choose! a ha using hz
  have eq : ∑ i ∈ s, (a i : ZMod p) • B i = 0 := by
    apply Subtype.ext
    change (S p A).subtype _ = 0
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun i hi => (scalar (B i) (a i)).trans (ha i hi))).trans
      (by unfold z; rw [← Finset.smul_sum,hs,smul_zero])
  have zero := linearIndependent_iff'.mp B.linearIndependent s (fun i => (a i : ZMod p)) eq l hl
  have vanish : p^m • x l = 0 := by
    rw [show p^m • x l = z l from rfl,← ha l hl,← scalar,zero,zero_smul]
    rfl
  have le := Nat.le_of_dvd (pow_pos hp.out.pos m) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr vanish)
  rw [hn,hm] at le
  exact (pow_lt_pow_right₀ hp.out.one_lt m.lt_succ_self).not_ge le

def W (c : I → ℕ → A) := ⨆ i, C (c i)

include r in
lemma divisible_W : Divisible (W c) := by
  apply Closure.generated
  intro i
  obtain ⟨e,_⟩ := iso hp.out (r i)
  exact Closure.image e.toAddMonoidHom e.surjective (divP p hp.out)

include first in
lemma spans : S p A ≤ W c := by
  intro x hx
  let y : S p A := ⟨x,hx⟩
  have e := congrArg (S p A).subtype (B.linearCombination_repr y)
  rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum] at e
  change (S p A).subtype y ∈ W c
  rw [← e]
  refine (W c).sum_mem fun i _ => ?_
  rw [← ZMod.intCast_zmod_cast (B.repr y i),Int.cast_smul_eq_zsmul,map_zsmul]
  exact (W c).zsmul_mem (show (B i).val ∈ W c by
    rw [← first]
    exact (le_iSup (fun j => C (c j)) i) (subset_closure (Set.mem_range_self _))) _

lemma full {D : AddSubgroup A} (hD : Divisible D) (sub : S p A ≤ D)
    (hA : ∀ x : A, ∃ n : ℕ, addOrderOf x = p^n) : D = ⊤ := by
  suffices ∀ n : ℕ, ∀ x : A, p^n • x = 0 → x ∈ D from eq_top_iff.mpr (fun x _ => by
    obtain ⟨n,hn⟩ := hA x
    exact this n x (addOrderOf_dvd_iff_nsmul_eq_zero.mp hn.dvd))
  intro n
  induction n with
  | zero =>
    intro x h
    rw [pow_zero,one_smul] at h
    exact h.symm ▸ D.zero_mem
  | succ n ih =>
    intro x h
    have hx : p^n • x ∈ D := sub (show p • p^n • x = 0 by rw [← mul_smul,← pow_succ',h])
    obtain ⟨w,hw⟩ := hD _ (pow_pos hp.out.pos n) ⟨_,hx⟩
    have he : p^n • w.val = p^n • x := congrArg Subtype.val hw
    have hm := ih (x-w.val) (by rw [smul_sub,he,sub_self])
    exact (sub_add_cancel x w.val) ▸ D.add_mem hm w.2

lemma full_by_summand {D : AddSubgroup A} (hD : Divisible D) (sub : S p A ≤ D)
    (hA : ∀ x : A, ∃ n : ℕ, addOrderOf x = p^n) : D = ⊤ := by
  obtain ⟨T,hT⟩ := (Extension.summand D hD).1
  have t : T = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    obtain ⟨n,hn⟩ := hA x
    cases n with
    | zero => exact AddMonoid.addOrderOf_eq_one_iff.mp hn
    | succ n =>
      have h : p^n • x ∈ S p A := by
        change p • p^n • x = 0
        rw [← mul_smul,← pow_succ']
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hn.dvd
      have z : p^n • x ∈ D ⊓ T := ⟨sub h,T.nsmul_mem hx _⟩
      rw [hT.inf_eq_bot,mem_bot] at z
      have le := Nat.le_of_dvd (pow_pos hp.out.pos n) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr z)
      rw [hn] at le
      exact False.elim ((pow_lt_pow_right₀ hp.out.one_lt n.lt_succ_self).not_ge le)
  simpa [t] using hT.sup_eq_top

include r first in
theorem basis (hA : ∀ x : A, ∃ n : ℕ, addOrderOf x = p^n) :
    (∀ i, Nonempty (P p ≃+ C (c i)) ∧ ∀ x : A, (x ∈ C (c i) ∧ p • x = 0) ↔
      x ∈ zmultiples (B i).val) ∧
    (∀ (s : Finset I) (x : I → A), (∀ i ∈ s, x i ∈ C (c i)) → (∑ i ∈ s, x i = 0) →
      ∀ i ∈ s, x i = 0) ∧ W c = ⊤ ∧
    ∃ e : (I →₀ ↥(P p)) ≃+ A, ∀ i n, e (Finsupp.single i (gen p hp.out (n+1))) = c i n := by
  classical
  choose f hf using fun i => iso hp.out (r i)
  have all := full (divisible_W c r) (spans B c first) hA
  have ind := direct B c r first hA
  refine ⟨fun i => ⟨⟨f i⟩,fun x => by rw [← first]; exact killed_part hp.out (r i) x⟩,
    ind,all,?_⟩
  let g (i : I) := (C (c i)).subtype.comp (f i).toAddMonoidHom
  let t := Finsupp.liftAddHom g
  have inj : Function.Injective t := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have eq : ∑ i ∈ x.support, g i (x i) = 0 := hx
    have h := ind x.support (fun i => g i (x i)) (fun i _ => (f i (x i)).2) eq
    apply Finsupp.ext
    intro i
    by_cases hi : i ∈ x.support
    · apply (f i).injective
      rw [zero_apply,map_zero]
      exact Subtype.ext (h i hi)
    · exact Finsupp.notMem_support_iff.mp hi
  have onto : Function.Surjective t := by
    have le : W c ≤ t.range := by
      refine iSup_le fun i x hx => ?_
      obtain ⟨a,ha⟩ := (f i).surjective ⟨x,hx⟩
      exact ⟨Finsupp.single i a,(Finsupp.liftAddHom_apply_single g i a).trans (congrArg Subtype.val ha)⟩
    rw [all] at le
    exact fun x => le (mem_top x)
  exact ⟨AddEquiv.ofBijective t ⟨inj,onto⟩,fun i n =>
    (Finsupp.liftAddHom_apply_single g i _).trans (hf i n)⟩

theorem decomposition (A : Type u) [AddCommGroup A] (p : ℕ) [Fact p.Prime] (ha : Divisible A)
    (hA : ∀ x : A, ∃ n : ℕ, p^n • x = 0) :
    ∃ I : Type u, Nonempty (A ≃+ (I →₀ ↥(P p))) := by
  let B := Module.Free.chooseBasis (ZMod p) (S p A)
  obtain ⟨c,hc,h⟩ := chains B ha
  have orders (x : A) : ∃ n : ℕ, addOrderOf x = p^n := by
    obtain ⟨n,hn⟩ := hA x
    obtain ⟨m,_,e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
    exact ⟨m,e⟩
  obtain ⟨e,_⟩ := (basis B c hc h orders).2.2.2
  exact ⟨_,⟨e.symm⟩⟩

theorem recognition (A : Type u) [AddCommGroup A] (p : ℕ) [hp : Fact p.Prime]
    (ha : Divisible A) (hA : ∀ x : A, ∃ n : ℕ, p^n • x = 0) :
    (∀ (x : S p A) (a : ℤ), ((a : ZMod p) • x : S p A).val = a • x.val) ∧
    (∀ (I : Type u) (B : Module.Basis I (ZMod p) (S p A)),
      (∃ t : I → ℕ → A, (∀ i, Roots p (t i)) ∧ ∀ i, t i 0 = (B i).val) ∧
      ∀ c : I → ℕ → A, (∀ i, Roots p (c i)) → (∀ i, c i 0 = (B i).val) →
      (∀ i, Nonempty (P p ≃+ C (c i)) ∧ ∀ x : A, (x ∈ C (c i) ∧ p • x = 0) ↔
        x ∈ zmultiples (B i).val) ∧
      (∀ (s : Finset I) (x : I → A), (∀ i ∈ s, x i ∈ C (c i)) → (∑ i ∈ s, x i = 0) →
        ∀ i ∈ s, x i = 0) ∧ W c = ⊤ ∧
      ∃ e : (I →₀ ↥(P p)) ≃+ A, ∀ i n, e (Finsupp.single i (gen p hp.out (n+1))) = c i n) ∧
    ∃ I : Type u, Nonempty (A ≃+ (I →₀ ↥(P p))) := by
  refine ⟨scalar,fun _ B => ⟨chains B ha,fun c r first => basis B c r first ?_⟩,
    decomposition A p ha hA⟩
  intro x
  obtain ⟨n,hn⟩ := hA x
  obtain ⟨m,_,e⟩ := (Nat.dvd_prime_pow hp.out).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hn)
  exact ⟨m,e⟩

end Arche.Lessons.Astra.AbelianDivisible2.Socle
