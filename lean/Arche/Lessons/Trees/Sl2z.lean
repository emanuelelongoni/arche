import Mathlib

namespace Arche.Lessons.Trees.Sl2z

open Matrix ModularGroup Subgroup
abbrev M := Matrix.SpecialLinearGroup (Fin 2) ℤ
def U : M := .mk !![0,-1;1,1] (by simp [det_fin_two_of])

lemma neg : (-1 : M) ≠ 1 := by
  intro e
  exact (show (-1 : M) 0 0 ≠ (1 : M) 0 0 by decide) (congrArg (fun m : M => m 0 0) e)

/-- grp.trees.eg-sl2z, the two matrix orders. -/
theorem orders : S^2 = -1 ∧ U^3 = -1 ∧ orderOf S = 4 ∧ orderOf U = 6 := by
  have sq : S^2 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have cube : U^3 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have u2 : U^2 ≠ 1 := by
    intro e
    exact (show (U^2 : M) 0 0 ≠ (1 : M) 0 0 by decide) (congrArg (fun m : M => m 0 0) e)
  have f : (-1 : M)^2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  refine ⟨sq,cube,?_,?_⟩
  · apply orderOf_eq_of_pow_and_pow_div_prime
    · rw [show 4 = 2*2 by rfl, pow_mul,sq,f]
    · intro p hp hd
      have := hp.two_le
      have := Nat.le_of_dvd (by decide : 0 < 4) hd
      interval_cases p <;> first | contradiction | exact sq ▸ neg
  · apply orderOf_eq_of_pow_and_pow_div_prime
    · rw [show 6 = 3*2 by rfl,pow_mul,cube,f]
    · intro p hp hd
      have := hp.two_le
      have := Nat.le_of_dvd (by decide : 0 < 6) hd
      interval_cases p
      · exact fun h => neg (cube.symm.trans h)
      · exact u2
      all_goals norm_num at hd
      norm_num at hp

variable {P : Type} [Group P] (s u : P)
-- Universal property on cyclic generators, with their involutions identified.
structure Amalgam : Prop where
  gen : closure {s,u} = ⊤
  four : s^4 = 1
  common : s^2 = u^3
  extend : ∀ (Q : Type) [Group Q] (a b : Q), a^4 = 1 → a^2 = b^3 →
    ∃ f : P →* Q, f s = a ∧ f u = b

lemma central (h : Amalgam s u) : (zpowers (s^2)).Normal := by
  apply normal_of_le_center
  rw [zpowers_le,mem_center_iff]
  have sub : closure {s,u} ≤ centralizer {s^2} := by
    rw [closure_le]
    rintro x (rfl | hx)
    · rw [SetLike.mem_coe,mem_centralizer_iff]
      simp [pow_succ,mul_assoc]
    · have e : x = u := hx
      subst x
      rw [SetLike.mem_coe,mem_centralizer_iff,h.common]
      simp [pow_succ,mul_assoc]
  intro x
  exact (mem_centralizer_iff.mp (sub (h.gen.symm ▸ mem_top x)) _ rfl).symm

/-- grp.trees.eg-sl2z, the quotient has the universal property of C₂ ∗ C₃. -/
theorem projective (h : Amalgam s u) (Q : Type) [Group Q] (a b : Q)
    (ha : a^2 = 1) (hb : b^3 = 1) :
    let N := zpowers (s^2)
    letI := central s u h
    ∃! f : P ⧸ N →* Q, f s = a ∧ f u = b := by
  let N := zpowers (s^2)
  let : N.Normal := central s u h
  obtain ⟨f,fs,fu⟩ := h.extend Q a b
    (by rw [show 4 = 2*2 by rfl,pow_mul,ha,one_pow]) (ha.trans hb.symm)
  have ker : N ≤ f.ker := zpowers_le.mpr (by rw [MonoidHom.mem_ker,map_pow,fs,ha])
  refine ⟨QuotientGroup.lift N f ker, ⟨fs,fu⟩, ?_⟩
  rintro g ⟨gs,gu⟩
  have eq : g.comp (QuotientGroup.mk' N) = f := by
    apply MonoidHom.eq_of_eqOn_dense h.gen
    rintro x (rfl | hx)
    · exact gs.trans fs.symm
    · have : x = u := hx
      subst x
      exact gu.trans fu.symm
  ext x
  exact DFunLike.congr_fun eq x

-- The two consequences of the cited free product, expressed before quotienting.
structure ProjectiveFree : Prop where
  extend : ∀ (Q : Type) [Group Q] (a b : Q), a^2 = 1 → b^3 = 1 →
    ∃ f : M →* Q, f S = a ∧ f U = b
  generate : ∀ H : Subgroup M, S ∈ H → U ∈ H → ∀ x : M, x ∈ H ∨ (-1 : M)*x ∈ H

/-- grp.trees.eg-sl2z, the canonical map from the cyclic amalgam. -/
theorem identify (h : Amalgam s u) (psl : ProjectiveFree) :
    ∃ e : P ≃* M, e s = S ∧ e u = U := by
  classical
  obtain ⟨sq,cube,os,_⟩ := orders
  obtain ⟨f,fs,fu⟩ := h.extend M S U (os ▸ pow_orderOf_eq_one S) (sq.trans cube.symm)
  let N := zpowers (s^2)
  let : N.Normal := central s u h
  let q := QuotientGroup.mk' N
  have qs : q s ^ 2 = 1 := by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (mem_zpowers _)
  have qu : q u ^ 3 = 1 := by rw [← map_pow, ← h.common, map_pow, qs]
  obtain ⟨r,rs,ru⟩ := psl.extend (P ⧸ N) (q s) (q u) qs qu
  have desc : r.comp f = q := by
    apply MonoidHom.eq_of_eqOn_dense h.gen
    rintro x (rfl | hx)
    · rw [MonoidHom.comp_apply,fs,rs]
    · have : x = u := hx
      rw [this,MonoidHom.comp_apply,fu,ru]
  have ker : f.ker ≤ N := by
    intro x hx
    apply (QuotientGroup.eq_one_iff x).mp
    change q x = 1
    rw [← desc,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]
  have image : f (s^2) = -1 := by rw [map_pow,fs,sq]
  have zorder : orderOf (s^2) = 2 := by
    apply orderOf_eq_of_pow_and_pow_div_prime
    · rw [← pow_mul]; exact h.four
    · intro p hp hd
      have e : p = 2 := le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le
      rw [e, Nat.div_self (by decide : 0 < 2), pow_one]
      intro he
      exact neg (image.symm.trans (by rw [he,map_one]))
  have inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff,eq_bot_iff]
    intro x hx
    have hz : IsOfFinOrder (s^2) := orderOf_pos_iff.mp (by omega)
    have hx' := hz.mem_zpowers_iff_mem_range_orderOf.mp (ker hx)
    rw [zorder] at hx'
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx'
    have lt := Finset.mem_range.mp hn
    interval_cases n
    · simp
    · rw [pow_one] at hx
      exact (neg (image.symm.trans (MonoidHom.mem_ker.mp hx))).elim
  have onto : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top,Subgroup.eq_top_iff']
    intro x
    rcases psl.generate f.range ⟨s,fs⟩ ⟨u,fu⟩ x with hx|hx
    · exact hx
    · exact (f.range.mul_mem_cancel_left ⟨s^2,image⟩).mp hx
  exact ⟨MulEquiv.ofBijective f ⟨inj,onto⟩,fs,fu⟩

def Allowed (n : ℕ) := n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6

/-- grp.trees.eg-sl2z, finite subgroup classification using the tree theorem. -/
theorem classify (h : Amalgam s u) (psl : ProjectiveFree)
    (trees : ∀ H : Subgroup P, Finite H → ∃ t : P,
      H.map (MulAut.conj t).toMonoidHom ≤ zpowers s ∨
      H.map (MulAut.conj t).toMonoidHom ≤ zpowers u)
    (F : Subgroup M) [Finite F] :
    (∃ x : M, F.map (MulAut.conj x).toMonoidHom ≤ zpowers S ∨
      F.map (MulAut.conj x).toMonoidHom ≤ zpowers U) ∧ IsCyclic F ∧ Allowed (Nat.card F) := by
  obtain ⟨e,es,eu⟩ := identify s u h psl
  let H := F.map e.symm.toMonoidHom
  obtain ⟨t,ht⟩ := trees H (Finite.of_surjective _ (e.symm.subgroupMap F).surjective)
  let a := MulAut.conj (e t)
  let B := F.map a.toMonoidHom
  have transport (p : P) (le : H.map (MulAut.conj t).toMonoidHom ≤ zpowers p) :
      B ≤ zpowers (e p) := by
    change B ≤ zpowers (e.toMonoidHom p)
    rw [← MonoidHom.map_zpowers]
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨_,le ⟨e.symm x,⟨x,hx,rfl⟩,rfl⟩,?_⟩
    simp [a,MulAut.conj_apply]
  have incl : B ≤ zpowers S ∨ B ≤ zpowers U := by
    rw [← es,← eu]
    exact ht.imp (transport s) (transport u)
  have data : IsCyclic B ∧ (Nat.card B ∣ 4 ∨ Nat.card B ∣ 6) := by
    rw [← orders.2.2.1, ← orders.2.2.2, ← Nat.card_zpowers, ← Nat.card_zpowers]
    rcases incl with le|le
    · exact ⟨isCyclic_of_le le, Or.inl (card_dvd_of_le le)⟩
    · exact ⟨isCyclic_of_le le, Or.inr (card_dvd_of_le le)⟩
  refine ⟨⟨e t,incl⟩,(a.subgroupMap F).isCyclic.mpr data.1,?_⟩
  rw [Nat.card_congr (a.subgroupMap F).toEquiv]
  change Allowed (Nat.card B)
  have bound : Nat.card B ≤ 6 := data.2.elim
    (fun h4 => (Nat.le_of_dvd (by decide : 0 < 4) h4).trans (by decide))
    (Nat.le_of_dvd (by decide : 0 < 6))
  have hd := data.2
  generalize Nat.card B = n at *
  interval_cases n <;> norm_num [Allowed] at *

/-- grp.trees.eg-sl2z, all five sizes occur. -/
theorem occur (n : ℕ) (hn : Allowed n) : ∃ F : Subgroup M, Finite F ∧ Nat.card F = n := by
  have make (x : M) (k : ℕ) (h : orderOf x = k) (pos : 0 < k) :
      ∃ F : Subgroup M, Finite F ∧ Nat.card F = k := by
    have eq := (Nat.card_zpowers x).trans h
    exact ⟨_,Nat.finite_of_card_ne_zero (eq.symm ▸ pos.ne'),eq⟩
  rcases hn with rfl|rfl|rfl|rfl|rfl
  · exact make 1 1 orderOf_one (by decide)
  · exact make (S^2) 2 (by rw [orderOf_pow' _ (by decide : 2 ≠ 0),orders.2.2.1]; rfl) (by decide)
  · exact make (U^2) 3 (by rw [orderOf_pow' _ (by decide : 2 ≠ 0),orders.2.2.2]; rfl) (by decide)
  · exact make S 4 orders.2.2.1 (by decide)
  · exact make U 6 orders.2.2.2 (by decide)

end Arche.Lessons.Trees.Sl2z
