import Arche.Lessons.Astra.LinearProjectiveSpace1.Extend
import Arche.Lessons.Astra.LinearProjectiveSpace1.Triples
import Arche.Lessons.Astra.LinearProjectiveSpace2.Triangles
import Arche.Lessons.Astra.LinearTransvections1.Perfect

/-! Certificates for the solutions of the projective space exercises 5 to 12. -/

namespace Arche.Lessons.Sol.L4.B34

open Matrix MulAction Projectivization Module
open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise
open Arche.Lessons.Astra.LinearProjectiveSpace1
open Arche.Lessons.Astra.LinearProjectiveSpace2

section General
variable {F : Type*} [Field F] {n : ℕ}

lemma exists_gl (t : (Fin n → F) ≃ₗ[F] (Fin n → F)) :
    ∃ g : GL (Fin n) F, ∀ v, g.val *ᵥ v = t v := by
  refine ⟨GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv t), fun v => ?_⟩
  have h : GeneralLinearGroup.toLin
      (GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv t))
      = LinearMap.GeneralLinearGroup.ofLinearEquiv t := MulEquiv.apply_symm_apply _ _
  have := congrArg (fun u : LinearMap.GeneralLinearGroup F (Fin n → F) => u.val v) h
  exact this

lemma act_mk (g : GL (Fin n) F) (v : Fin n → F) (hv : v ≠ 0) (h : g.val *ᵥ v ≠ 0) :
    g • (mk F v hv : ℙ F (Fin n → F)) = mk F (g.val *ᵥ v) h := rfl

lemma mulVec_ne (g : GL (Fin n) F) {v : Fin n → F} (hv : v ≠ 0) : g.val *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have := congrArg (fun w => (g⁻¹ : GL (Fin n) F).val *ᵥ w) h
  simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this

lemma indep_of_ne {v w : Fin n → F} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : (mk F v hv : ℙ F (Fin n → F)) ≠ mk F w hw) : LinearIndependent F ![v, w] := by
  rw [LinearIndependent.pair_iff' hv]
  intro a ha
  apply h
  symm
  rw [mk_eq_mk_iff']
  exact ⟨a, ha⟩

lemma exists_outside {m : ℕ} {v : Fin m → Fin n → F} (hv : LinearIndependent F v) (h : m < n) :
    ∃ z, LinearIndependent F (Fin.snoc v z : Fin (m+1) → Fin n → F) := by
  obtain ⟨z, hz⟩ : ∃ z : Fin n → F, z ∉ Submodule.span F (Set.range v) := by
    by_contra hc
    push Not at hc
    have : Submodule.span F (Set.range v) = ⊤ := Submodule.eq_top_iff'.mpr hc
    have h2 := finrank_span_eq_card hv
    rw [this, finrank_top, finrank_pi] at h2
    simp at h2
    omega
  exact ⟨z, linearIndependent_finSnoc.mpr ⟨hv, hz⟩⟩

lemma two_dim (L : Space.Line n F) (_e : Fin n → F) :
    ∃ w : Fin 2 → (Fin n → F), LinearIndependent F w ∧ Submodule.span F (Set.range w) = L.val := by
  let b := (finBasisOfFinrankEq F L.val L.property)
  refine ⟨fun i => (b i).val, b.linearIndependent.map' L.val.subtype (Submodule.ker_subtype _), ?_⟩
  have : (fun i => (b i).val) = L.val.subtype ∘ b := rfl
  rw [this, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]

/-! ### Exercise 5 -/

def Qset (x : ℙ F (Fin n → F)) : Set (GL (Fin n) F) :=
  {g | ∃ f : (Fin n → F) →ₗ[F] F, f x.rep = 0 ∧ ∀ v, g.val *ᵥ v = v + f v • x.rep}

lemma Q_move {x : ℙ F (Fin n → F)} {v : Fin n → F} (hv : v ≠ 0) (hx : mk F v hv ≠ x) (c : F) :
    ∃ g ∈ Qset x, g.val *ᵥ v = v + c • x.rep := by
  have hn : v ∉ Submodule.span F {x.rep} := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    apply hx
    conv => rhs; rw [← mk_rep x]
    rw [mk_eq_mk_iff']
    exact ⟨a, ha⟩
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have h0 : f x.rep = 0 := by
    have : f x.rep ∈ (Submodule.span F {x.rep}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)
    rw [hf0] at this
    simpa using this
  let f' : (Fin n → F) →ₗ[F] F := (c * (f v)⁻¹) • f
  have h0' : f' x.rep = 0 := by simp [f', h0]
  obtain ⟨g, hg⟩ := exists_gl (LinearEquiv.transvection h0')
  have hg' : ∀ w, g.val *ᵥ w = w + f' w • x.rep := fun w => by
    rw [hg]; show w + f' w • x.rep = _
    rfl
  refine ⟨g, ⟨f', h0', hg'⟩, ?_⟩
  rw [hg']
  simp [f', hf]

/-- x.grp.linear.projective-space.05.solution -/
theorem s05 (F : Type*) [Field F] :
    (∀ n : ℕ, 3 ≤ n → ∀ x : ℙ F (Fin n → F),
      (∀ y z : ℙ F (Fin n → F), y ≠ x → z ≠ x → ∃ g ∈ stabilizer (GL (Fin n) F) x, g • y = z) ∧
      (∀ L M : Space.Line n F, x.submodule ≤ L.val → x.submodule ≤ M.val →
        ∃ g ∈ stabilizer (GL (Fin n) F) x, Space.image g L.val = M.val) ∧
      (∀ L M : Space.Line n F, ¬ x.submodule ≤ L.val → ¬ x.submodule ≤ M.val →
        ∃ g ∈ stabilizer (GL (Fin n) F) x, Space.image g L.val = M.val) ∧
      (¬ ∀ y z y' z' : ℙ F (Fin n → F), y ≠ x → z ≠ x → y' ≠ x → z' ≠ x → y ≠ z → y' ≠ z' →
        ∃ g ∈ stabilizer (GL (Fin n) F) x, g • y = y' ∧ g • z = z') ∧
      (¬ ∀ y z : ℙ F (Fin n → F), y ≠ x → z ≠ x → ∃ g ∈ Qset x, g • y = z) ∧
      (∀ (v : Fin n → F) (hv : v ≠ 0), mk F v hv ≠ x → ∀ p : ℙ F (Fin n → F),
        ((∃ g ∈ Qset x, g • mk F v hv = p) ↔
          ∃ (c : F) (h : v + c • x.rep ≠ 0), p = mk F (v + c • x.rep) h) ∧
        ((∃ g ∈ Qset x, g • mk F v hv = p) ↔
          p.submodule ≤ x.submodule ⊔ (mk F v hv : ℙ F (Fin n → F)).submodule ∧ p ≠ x))) ∧
    (∀ x y z : ℙ F (Fin 2 → F), y ≠ x → z ≠ x → ∃ g ∈ Qset x, g • y = z) := by
  have orbit : ∀ (n : ℕ) (x : ℙ F (Fin n → F)) (v : Fin n → F) (hv : v ≠ 0), mk F v hv ≠ x →
      ∀ p : ℙ F (Fin n → F), (∃ g ∈ Qset x, g • mk F v hv = p) ↔
        ∃ (c : F) (h : v + c • x.rep ≠ 0), p = mk F (v + c • x.rep) h := by
    intro n x v hv hx p
    constructor
    · rintro ⟨g, ⟨f, hf, hg⟩, rfl⟩
      have h : v + f v • x.rep ≠ 0 := hg v ▸ mulVec_ne g hv
      refine ⟨f v, h, ?_⟩
      rw [act_mk g v hv (mulVec_ne g hv), mk_eq_mk_iff']
      exact ⟨1, by rw [one_smul, hg]⟩
    · rintro ⟨c, h, rfl⟩
      obtain ⟨g, hg, hgv⟩ := Q_move hv hx c
      refine ⟨g, hg, ?_⟩
      rw [act_mk g v hv (mulVec_ne g hv), mk_eq_mk_iff']
      exact ⟨1, by rw [one_smul, hgv]⟩
  refine ⟨fun n hn x => ?_, ?_⟩
  swap
  · intro x y z hy hz
    have hi : LinearIndependent F ![x.rep, y.rep] :=
      indep_of_ne x.rep_ne_zero y.rep_ne_zero (by rw [mk_rep, mk_rep]; exact hy.symm)
    have hs := hi.span_eq_top_of_card_eq_finrank (by simp)
    have hz' : z.rep ∈ Submodule.span F {x.rep, y.rep} := by
      rw [show ({x.rep, y.rep} : Set (Fin 2 → F)) = Set.range ![x.rep, y.rep] by
        rw [Matrix.range_cons_cons_empty], hs]
      trivial
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hz'
    have hb : b ≠ 0 := by
      rintro rfl
      apply hz
      rw [← mk_rep z, ← mk_rep x, mk_eq_mk_iff']
      exact ⟨a, by simpa using hab⟩
    have h : y.rep + (b⁻¹ * a) • x.rep ≠ 0 := by
      intro h
      have := LinearIndependent.pair_iff.mp hi (b⁻¹ * a) 1 (by rw [one_smul, add_comm]; exact h)
      exact one_ne_zero this.2
    have key := (orbit 2 x y.rep y.rep_ne_zero (by rwa [mk_rep]) z).mpr ⟨b⁻¹ * a, h, by
      conv => lhs; rw [← mk_rep z]
      rw [mk_eq_mk_iff']
      refine ⟨b, ?_⟩
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ hb, add_comm, hab]⟩
    rwa [mk_rep] at key
  have two : ∀ {a b c d : ℙ F (Fin n → F)}, a ≠ b → c ≠ d →
      ∃ g : GL (Fin n) F, g • a = c ∧ g • b = d := by
    have h2 := (Extend.basisRoute F n (by omega)).2.1.1
    intro a b c d hab hcd
    exact is_two_pretransitive_iff.mp h2 hab hcd
  have trans : ∀ y z : ℙ F (Fin n → F), y ≠ x → z ≠ x →
      ∃ g ∈ stabilizer (GL (Fin n) F) x, g • y = z := by
    intro y z hy hz
    obtain ⟨g, h1, h2⟩ := two (a := x) (b := y) (c := x) (d := z) hy.symm hz.symm
    exact ⟨g, h1, h2⟩
  refine ⟨trans, ?_, ?_, ?_, ?_, ?_⟩
  · intro L M hL hM
    have pick : ∀ N : Space.Line n F, x.submodule ≤ N.val →
        ∃ y : ℙ F (Fin n → F), y ≠ x ∧ N.val = x.submodule ⊔ y.submodule := by
      intro N hN
      obtain ⟨w, hw, hwN⟩ : ∃ w ∈ N.val, w ∉ x.submodule := by
        by_contra hc
        push Not at hc
        have h1 := Submodule.finrank_mono (show N.val ≤ x.submodule from hc)
        rw [N.property, x.finrank_submodule] at h1
        omega
      have hw0 : w ≠ 0 := fun h => hwN (h ▸ zero_mem _)
      have hne : mk F w hw0 ≠ x := by
        intro h
        apply hwN
        rw [← h, submodule_mk]
        exact Submodule.mem_span_singleton_self _
      refine ⟨mk F w hw0, hne, ?_⟩
      exact (Space.line x (mk F w hw0) hne.symm).2 N hN (by
        rw [submodule_mk, Submodule.span_singleton_le_iff_mem]; exact hw)
    obtain ⟨y, hy, ey⟩ := pick L hL
    obtain ⟨z, hz, ez⟩ := pick M hM
    obtain ⟨g, hg, h⟩ := trans y z hy hz
    refine ⟨g, hg, ?_⟩
    rw [ey, ez, Space.image, Submodule.map_sup]
    change Space.image g x.submodule ⊔ Space.image g y.submodule = _
    rw [← Space.img, ← Space.img]
    erw [mem_stabilizer_iff.mp hg, h]
  · intro L M hL hM
    have pick : ∀ N : Space.Line n F, ¬ x.submodule ≤ N.val →
        ∃ w : Fin 2 → (Fin n → F), LinearIndependent F (Fin.cons x.rep w : Fin 3 → Fin n → F) ∧
          Submodule.span F (Set.range w) = N.val := by
      intro N hN
      obtain ⟨w, hw, hs⟩ := two_dim N x.rep
      refine ⟨w, linearIndependent_finCons.mpr ⟨hw, ?_⟩, hs⟩
      rw [hs]
      intro h
      apply hN
      rw [submodule_eq, Submodule.span_singleton_le_iff_mem]
      exact h
    obtain ⟨u, hu, su⟩ := pick L hL
    obtain ⟨v, hv, sv⟩ := pick M hM
    obtain ⟨t, ht⟩ := Extend.matchLists hu hv
    obtain ⟨g, hg⟩ := exists_gl t
    refine ⟨g, ?_, ?_⟩
    · rw [mem_stabilizer_iff]
      conv => lhs; rw [← mk_rep x]
      conv => rhs; rw [← mk_rep x]
      rw [act_mk g _ x.rep_ne_zero (mulVec_ne g x.rep_ne_zero), mk_eq_mk_iff']
      refine ⟨1, ?_⟩
      rw [one_smul, hg]
      exact (ht 0).symm
    · rw [← su, ← sv, Space.image, Submodule.map_span, ← Set.range_comp]
      congr 2
      funext i
      change g.val *ᵥ u i = v i
      rw [hg]
      simpa using ht i.succ
  all_goals
    have h1 : LinearIndependent F ![x.rep] := LinearIndependent.of_subsingleton (0 : Fin 1) x.rep_ne_zero
    obtain ⟨a, ha⟩ := exists_outside h1 (by omega)
    have ea : (Fin.snoc ![x.rep] a : Fin 2 → Fin n → F) = ![x.rep, a] := by
      funext i; fin_cases i <;> rfl
    rw [ea] at ha
    obtain ⟨b, hb⟩ := exists_outside ha (by omega)
    have eb : (Fin.snoc ![x.rep, a] b : Fin 3 → Fin n → F) = ![x.rep, a, b] := by
      funext i; fin_cases i <;> rfl
    rw [eb] at hb
    have li : ∀ r s t : F, r • x.rep + s • a + t • b = 0 → r = 0 ∧ s = 0 ∧ t = 0 := by
      intro r s t h
      have := Fintype.linearIndependent_iff.mp hb ![r, s, t] (by simpa [Fin.sum_univ_three] using h)
      exact ⟨this 0, this 1, this 2⟩
    have a0 : a ≠ 0 := fun h => by
      have := li 0 1 0 (by simp [h])
      exact one_ne_zero this.2.1
    have b0 : b ≠ 0 := fun h => by
      have := li 0 0 1 (by simp [h])
      exact one_ne_zero this.2.2
    have ea0 : x.rep + a ≠ 0 := fun h => by
      have := li 1 1 0 (by simpa using h)
      exact one_ne_zero this.1
    have nx : ∀ (w : Fin n → F) (hw : w ≠ 0), (∀ r : F, r • x.rep ≠ w) → mk F w hw ≠ x := by
      intro w hw h e
      rw [← mk_rep x, mk_eq_mk_iff'] at e
      obtain ⟨r, hr⟩ := e
      exact h r hr
    have yx : mk F a a0 ≠ x := nx a a0 (fun r h => by
      have := li r (-1) 0 (by rw [h]; module)
      exact one_ne_zero (neg_eq_zero.mp this.2.1))
    have zx : mk F _ ea0 ≠ x := nx _ ea0 (fun r h => by
      have := li (r - 1) (-1) 0 (by rw [sub_smul, h]; module)
      exact one_ne_zero (neg_eq_zero.mp this.2.1))
    have bx : mk F b b0 ≠ x := nx b b0 (fun r h => by
      have := li r 0 (-1) (by rw [h]; module)
      exact one_ne_zero (neg_eq_zero.mp this.2.2))
  · intro H
    have yz : mk F a a0 ≠ mk F _ ea0 := by
      intro e
      rw [mk_eq_mk_iff'] at e
      obtain ⟨r, hr⟩ := e
      have := li r (r - 1) 0 (by
        rw [← sub_eq_zero] at hr
        rw [← hr]; module)
      have h0 := this.1
      have h1 := this.2.1
      rw [h0] at h1
      simp at h1
    have yb : mk F a a0 ≠ mk F b b0 := by
      intro e
      rw [mk_eq_mk_iff'] at e
      obtain ⟨r, hr⟩ := e
      have := li 0 (-1) r (by rw [hr]; module)
      exact one_ne_zero (neg_eq_zero.mp this.2.1)
    obtain ⟨g, hg, h1', h2'⟩ := H _ _ _ _ yx zx yx bx yz yb
    have gx : g • (mk F x.rep x.rep_ne_zero : ℙ F (Fin n → F)) = mk F x.rep x.rep_ne_zero := by
      rw [mk_rep]; exact hg
    rw [act_mk g _ x.rep_ne_zero (mulVec_ne g x.rep_ne_zero), mk_eq_mk_iff'] at gx
    rw [act_mk g _ a0 (mulVec_ne g a0), mk_eq_mk_iff'] at h1'
    rw [act_mk g _ ea0 (mulVec_ne g ea0), mk_eq_mk_iff', Matrix.mulVec_add] at h2'
    obtain ⟨r, hr⟩ := gx
    obtain ⟨s, hs⟩ := h1'
    obtain ⟨t, ht⟩ := h2'
    have := li r s (-t) (by rw [hr, hs, neg_smul, ht]; module)
    have hr0 : r = 0 := this.1
    rw [hr0, zero_smul] at hr
    exact mulVec_ne g x.rep_ne_zero hr.symm
  · intro H
    obtain ⟨g, ⟨f, hf, hg⟩, h⟩ := H _ _ yx bx
    rw [act_mk g _ a0 (mulVec_ne g a0), mk_eq_mk_iff'] at h
    obtain ⟨s, hs⟩ := h
    rw [hg] at hs
    have := li (f a) 1 (-s) (by rw [neg_smul, hs]; module)
    exact one_ne_zero this.2.1
  · intro v hv hx p
    refine ⟨orbit n x v hv hx p, (orbit n x v hv hx p).trans ?_⟩
    have hi : LinearIndependent F ![x.rep, v] :=
      indep_of_ne x.rep_ne_zero hv (by rw [mk_rep]; exact hx.symm)
    constructor
    · rintro ⟨c, h, rfl⟩
      constructor
      · rw [submodule_mk, Submodule.span_singleton_le_iff_mem, submodule_eq, submodule_mk]
        exact add_mem (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
      · intro e
        replace e := e.trans (mk_rep x).symm
        rw [mk_eq_mk_iff'] at e
        obtain ⟨r, hr⟩ := e
        have := LinearIndependent.pair_iff.mp hi (c - r) 1 (by
          rw [sub_smul, hr, one_smul]; module)
        exact one_ne_zero this.2
    · rintro ⟨hp, hpx⟩
      rw [submodule_eq p, Submodule.span_singleton_le_iff_mem, submodule_eq x, submodule_mk] at hp
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hp
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hs : s ≠ 0 := by
        rintro rfl
        apply hpx
        conv => lhs; rw [← mk_rep p]
        conv => rhs; rw [← mk_rep x]
        rw [mk_eq_mk_iff']
        exact ⟨r, by simpa using hyz⟩
      have h : v + (s⁻¹ * r) • x.rep ≠ 0 := by
        intro h
        have := LinearIndependent.pair_iff.mp hi (s⁻¹ * r) 1 (by rw [one_smul, add_comm]; exact h)
        exact one_ne_zero this.2
      refine ⟨s⁻¹ * r, h, ?_⟩
      conv => lhs; rw [← mk_rep p]
      rw [mk_eq_mk_iff']
      refine ⟨s, ?_⟩
      rw [smul_add, smul_smul, mul_inv_cancel_left₀ hs, add_comm, hyz]

end General

/-! ### Exercise 6 -/

section Six
variable (F : Type*) [Field F] [Finite F]

lemma stab_count {G X : Type*} [Group G] [MulAction G X] (x0 : X) (S : Set X)
    (h : orbit G x0 = S) : Nat.card (stabilizer G x0) * Nat.card S = Nat.card G := by
  rw [mul_comm, ← h, ← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x0)

abbrev Pt := ℙ F (Fin 3 → F)
abbrev Sub := Submodule F (Fin 3 → F)

def Flags : Set (Pt F × Sub F) := {x | finrank F x.2 = 2 ∧ x.1.submodule ≤ x.2}

omit [Finite F] in
lemma smul_sub (g : GL (Fin 3) F) (L : Sub F) : g • L = Space.image g L := rfl

omit [Finite F] in
lemma flag_basis (x : Pt F × Sub F) (hx : x ∈ Flags F) :
    ∃ v : Fin 3 → Fin 3 → F, LinearIndependent F v ∧
      Submodule.span F {v 0} = x.1.submodule ∧ Submodule.span F {v 0, v 1} = x.2 := by
  obtain ⟨p, L⟩ := x
  obtain ⟨hL, hp⟩ := hx
  have h0 : p.rep ∈ L := by
    rw [submodule_eq, Submodule.span_singleton_le_iff_mem] at hp; exact hp
  obtain ⟨w, hw, hwp⟩ : ∃ w ∈ L, w ∉ Submodule.span F {p.rep} := by
    by_contra hc
    push Not at hc
    have h1 := Submodule.finrank_mono (show L ≤ Submodule.span F {p.rep} from hc)
    rw [hL, finrank_span_singleton p.rep_ne_zero] at h1
    omega
  have h1 : LinearIndependent F ![p.rep] :=
    LinearIndependent.of_subsingleton (0 : Fin 1) p.rep_ne_zero
  have h2 : LinearIndependent F ![p.rep, w] := by
    have : (Fin.snoc ![p.rep] w : Fin 2 → Fin 3 → F) = ![p.rep, w] := by
      funext i; fin_cases i <;> rfl
    rw [← this]
    exact linearIndependent_finSnoc.mpr ⟨h1, by rwa [Matrix.range_cons_empty]⟩
  obtain ⟨z, hz⟩ := exists_outside h2 (by omega)
  have : (Fin.snoc ![p.rep, w] z : Fin 3 → Fin 3 → F) = ![p.rep, w, z] := by
    funext i; fin_cases i <;> rfl
  rw [this] at hz
  refine ⟨_, hz, (submodule_eq p).symm, ?_⟩
  change Submodule.span F {p.rep, w} = L
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro y (rfl | rfl)
    · exact h0
    · exact hw
  · have := finrank_span_eq_card h2
    rw [Matrix.range_cons_cons_empty] at this
    rw [this, hL]; rfl

omit [Finite F] in
lemma flag_orbit (x : Pt F × Sub F) (hx : x ∈ Flags F) : orbit (GL (Fin 3) F) x = Flags F := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨?_, ?_⟩
    · change finrank F (Space.image g x.2) = 2
      rw [Space.image, LinearEquiv.finrank_map_eq]
      exact hx.1
    · change (g • x.1).submodule ≤ Space.image g x.2
      exact (Space.incidence g x.1 x.2).mp hx.2
  · intro hy
    obtain ⟨u, hu, u0, u1⟩ := flag_basis F x hx
    obtain ⟨v, hv, v0, v1⟩ := flag_basis F y hy
    obtain ⟨t, ht⟩ := Extend.matchLists hu hv
    obtain ⟨g, hg⟩ := exists_gl t
    have m : ∀ s : Set (Fin 3 → F), Space.image g (Submodule.span F s) =
        Submodule.span F (t '' s) := by
      intro s
      rw [Space.image, Submodule.map_span]
      congr 1
      exact Set.image_congr fun w _ => hg w
    refine ⟨g, ?_⟩
    apply Prod.ext
    · apply submodule_injective
      refine (Space.img g x.1).trans ?_
      rw [← u0, m, Set.image_singleton, ht, v0]
    · change Space.image g x.2 = y.2
      rw [← u1, m, Set.image_pair, ht, ht, v1]

/-- x.grp.linear.projective-space.06.solution -/
theorem s06 :
    let q := Nat.card F
    Nat.card (GL (Fin 3) F) = q^3 * (q-1)^3 * (q+1) * (q^2+q+1) ∧
    Nat.card (Pt F) = q^2+q+1 ∧
    Nat.card (Space.Line 3 F) = q^2+q+1 ∧
    (∀ x : Pt F, Nat.card (stabilizer (GL (Fin 3) F) x) = q^3 * (q-1)^3 * (q+1)) ∧
    (∀ L : Space.Line 3 F,
      Nat.card (stabilizer (GL (Fin 3) F) L.val) = q^3 * (q-1)^3 * (q+1)) ∧
    (∀ (x : Pt F) (L : Space.Line 3 F), x.submodule ≤ L.val →
      Nat.card {g : GL (Fin 3) F // g • x = x ∧ Space.image g L.val = L.val} = q^3 * (q-1)^3) ∧
    Nat.card {f : Pt F × Space.Line 3 F // f.1.submodule ≤ f.2.val} = (q^2+q+1) * (q+1) ∧
    (∀ g : GL (Fin 3) F,
      (g • (mk F (Pi.single 0 1) (by simp) : Pt F) = mk F (Pi.single 0 1) (by simp) ∧
        Space.image g (Submodule.span F {Pi.single 0 1, Pi.single 1 1}) =
          Submodule.span F {Pi.single 0 1, Pi.single 1 1}) ↔
        g.val 1 0 = 0 ∧ g.val 2 0 = 0 ∧ g.val 2 1 = 0) ∧
    (q = 3 → q^3 * (q-1)^3 * (q+1) = 864 ∧ q^3 * (q-1)^3 = 216 ∧ (q^2+q+1) * (q+1) = 52 ∧
      Nat.card (GL (Fin 3) F) = 11232 ∧ 864 * 13 = 11232 ∧ 11232 / 216 = 52) := by
  intro q
  have _ := Fintype.ofFinite F
  obtain ⟨k, hk⟩ : ∃ k, q = k + 2 := by
    have : 1 < q := Finite.one_lt_card
    exact ⟨q - 2, by omega⟩
  have s1 : q - 1 = k + 1 := by omega
  have gl : Nat.card (GL (Fin 3) F) = q^3 * (q-1)^3 * (q+1) * (q^2+q+1) := by
    rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card]
    change ∏ i : Fin 3, (q^3 - q^(i : ℕ)) = _
    have a : q^3 - 1 = (q-1) * (q^2+q+1) := by
      apply Nat.sub_eq_of_eq_add; rw [s1, hk]; ring
    have b : q^3 - q = q * ((q-1) * (q+1)) := by
      apply Nat.sub_eq_of_eq_add; rw [s1, hk]; ring
    have c : q^3 - q^2 = q^2 * (q-1) := by
      apply Nat.sub_eq_of_eq_add; rw [s1, hk]; ring
    rw [Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, a, b, c]
    ring
  have counts := (Space.space 3 F (by omega)).2.2.2.2.2.2.2.2.2 inferInstance
  obtain ⟨_, _, pts, _, online, lines, _, _⟩ := counts
  have pts' : Nat.card (Pt F) = q^2+q+1 := by
    change Nat.card (Duality.Point 3 F) = _
    rw [pts]
    simp [Finset.sum_range_succ, q]
    ring
  have lines' : Nat.card (Space.Line 3 F) = q^2+q+1 := by
    have hq : (q : ℚ) - 1 ≠ 0 := by
      rw [hk]; push_cast
      have : (0:ℚ) ≤ k := Nat.cast_nonneg k
      intro h; linarith
    have hq2 : (q : ℚ)^2 - 1 ≠ 0 := by
      rw [hk]; push_cast
      have : (0:ℚ) ≤ k := Nat.cast_nonneg k
      intro h; nlinarith
    have : (Nat.card (Space.Line 3 F) : ℚ) = (q : ℚ)^2 + q + 1 := by
      rw [lines]
      change (((q : ℚ)^3-1)*((q : ℚ)^(3-1)-1)) / (((q : ℚ)^2-1)*((q : ℚ)-1)) = _
      rw [div_eq_iff (mul_ne_zero hq2 hq)]
      ring
    exact_mod_cast this
  have flags : Nat.card {f : Pt F × Space.Line 3 F // f.1.submodule ≤ f.2.val}
      = (q^2+q+1) * (q+1) := by
    have e : {f : Pt F × Space.Line 3 F // f.1.submodule ≤ f.2.val} ≃
        Σ L : Space.Line 3 F, Space.On L.val :=
      { toFun := fun f => ⟨f.val.2, f.val.1, f.property⟩
        invFun := fun s => ⟨(s.2.val, s.1), s.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have _ : Finite (Space.Line 3 F) := inferInstance
    have _ := Fintype.ofFinite (Space.Line 3 F)
    have _ : ∀ L : Space.Line 3 F, Finite (Space.On L.val) := fun L => by
      have : Finite (Pt F) := inferInstance
      exact Subtype.finite
    rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun L _ => online L,
      Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, lines', smul_eq_mul]
  have fl : Nat.card (Flags F) = (q^2+q+1) * (q+1) := by
    rw [← flags]
    refine Nat.card_congr
      { toFun := fun x => ⟨(x.val.1, ⟨x.val.2, x.property.1⟩), x.property.2⟩
        invFun := fun f => ⟨(f.val.1, f.val.2.val), f.val.2.property, f.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have posq : 0 < q^2+q+1 := by positivity
  have flagstab : ∀ x ∈ Flags F, Nat.card (stabilizer (GL (Fin 3) F) x) = q^3 * (q-1)^3 := by
    intro x hx
    have h := stab_count (G := GL (Fin 3) F) (X := Pt F × Sub F) x (Flags F) (flag_orbit F x hx)
    rw [fl, gl] at h
    have pos : 0 < (q^2+q+1) * (q+1) := by positivity
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [h]; ring
  have ptflag : ∀ x : Pt F, ∃ L : Space.Line 3 F, x.submodule ≤ L.val := by
    intro x
    have h1 : LinearIndependent F ![x.rep] :=
      LinearIndependent.of_subsingleton (0 : Fin 1) x.rep_ne_zero
    obtain ⟨a, ha⟩ := exists_outside h1 (by omega)
    have ea : (Fin.snoc ![x.rep] a : Fin 2 → Fin 3 → F) = ![x.rep, a] := by
      funext i; fin_cases i <;> rfl
    rw [ea] at ha
    refine ⟨⟨_, (finrank_span_eq_card ha).trans rfl⟩, ?_⟩
    rw [submodule_eq, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨0, rfl⟩
  have lineflag : ∀ L : Space.Line 3 F, ∃ x : Pt F, x.submodule ≤ L.val := by
    intro L
    obtain ⟨w, hw, hs⟩ := two_dim L 0
    refine ⟨mk F (w 0) (hw.ne_zero 0), ?_⟩
    rw [submodule_mk, Submodule.span_singleton_le_iff_mem, ← hs]
    exact Submodule.subset_span ⟨0, rfl⟩
  have ptorbit : ∀ x : Pt F, orbit (GL (Fin 3) F) x = Set.univ := by
    intro x
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨L, hL⟩ := ptflag x
    obtain ⟨M, hM⟩ := ptflag y
    have : (y, M.val) ∈ orbit (GL (Fin 3) F) (x, L.val) := by
      rw [flag_orbit F (x, L.val) ⟨L.property, hL⟩]; exact ⟨M.property, hM⟩
    obtain ⟨g, hg⟩ := this
    exact ⟨g, congrArg Prod.fst hg⟩
  have lineorbit : ∀ L : Space.Line 3 F,
      orbit (GL (Fin 3) F) L.val = {N : Sub F | finrank F N = 2} := by
    intro L
    ext N
    constructor
    · rintro ⟨g, rfl⟩
      change finrank F (Space.image g L.val) = 2
      rw [Space.image, LinearEquiv.finrank_map_eq]; exact L.property
    · intro hN
      obtain ⟨x, hx⟩ := lineflag L
      obtain ⟨y, hy⟩ := lineflag ⟨N, hN⟩
      have : (y, N) ∈ orbit (GL (Fin 3) F) (x, L.val) := by
        rw [flag_orbit F (x, L.val) ⟨L.property, hx⟩]; exact ⟨hN, hy⟩
      obtain ⟨g, hg⟩ := this
      exact ⟨g, congrArg Prod.snd hg⟩
  have big : ∀ m, m * (q^2+q+1) = Nat.card (GL (Fin 3) F) → m = q^3 * (q-1)^3 * (q+1) := by
    intro m hm
    apply Nat.eq_of_mul_eq_mul_right posq
    rw [hm, gl]
  refine ⟨gl, pts', lines', ?_, ?_, ?_, flags, ?_, ?_⟩
  · intro x
    apply big
    have h := stab_count x Set.univ (ptorbit x)
    rwa [Nat.card_congr (Equiv.Set.univ (Pt F)), pts'] at h
  · intro L
    apply big
    have h := stab_count (G := GL (Fin 3) F) (X := Sub F) L.val _ (lineorbit L)
    have e : Nat.card {N : Sub F | finrank F N = 2} = q^2+q+1 := lines'
    rwa [e] at h
  · intro x L hxL
    rw [← flagstab (x, L.val) ⟨L.property, hxL⟩]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_)
    rw [mem_stabilizer_iff, Prod.smul_mk, Prod.mk.injEq, smul_sub]
  · intro g
    have e0 : (Pi.single 0 1 : Fin 3 → F) ≠ 0 := by simp
    have col : ∀ j : Fin 3, g.val *ᵥ Pi.single j 1 = fun i => g.val i j := by
      intro j; rw [Matrix.mulVec_single_one]; rfl
    have mem : ∀ v : Fin 3 → F,
        v ∈ Submodule.span F {(Pi.single 0 1 : Fin 3 → F), Pi.single 1 1} ↔ v 2 = 0 := by
      intro v
      rw [Submodule.mem_span_pair]
      constructor
      · rintro ⟨a, b, rfl⟩; simp
      · intro h
        refine ⟨v 0, v 1, ?_⟩
        funext i; fin_cases i <;> simp [h]
    constructor
    · rintro ⟨h1, h2⟩
      rw [act_mk g _ e0 (mulVec_ne g e0), mk_eq_mk_iff'] at h1
      obtain ⟨a, ha⟩ := h1
      rw [col] at ha
      have m1 : g.val *ᵥ Pi.single 1 1 ∈
          Submodule.span F {(Pi.single 0 1 : Fin 3 → F), Pi.single 1 1} := by
        refine h2.le ⟨Pi.single 1 1, Submodule.subset_span (.inr rfl), ?_⟩
        rfl
      rw [mem, col] at m1
      have a1 := congrFun ha 1
      have a2 := congrFun ha 2
      simp at a1 a2
      exact ⟨a1.symm, a2.symm, m1⟩
    · rintro ⟨h10, h20, h21⟩
      have c0 : g.val *ᵥ Pi.single 0 1 = g.val 0 0 • Pi.single 0 1 := by
        rw [col]; funext i; fin_cases i <;> simp [h10, h20]
      constructor
      · rw [act_mk g _ e0 (mulVec_ne g e0), mk_eq_mk_iff']
        exact ⟨_, c0.symm⟩
      · apply Submodule.eq_of_le_of_finrank_eq
        · rw [Space.image, Submodule.map_span, Submodule.span_le]
          rintro _ ⟨w, (rfl | rfl), rfl⟩
          · change g.val *ᵥ Pi.single 0 1 ∈ Submodule.span F _
            rw [mem, col]; exact h20
          · change g.val *ᵥ Pi.single 1 1 ∈ Submodule.span F _
            rw [mem, col]; exact h21
        · rw [Space.image, LinearEquiv.finrank_map_eq]
  · intro h3
    have h864 : q^3 * (q-1)^3 * (q+1) = 864 := by rw [h3]; norm_num
    have h216 : q^3 * (q-1)^3 = 216 := by rw [h3]; norm_num
    refine ⟨h864, h216, by rw [h3]; norm_num, ?_, rfl, rfl⟩
    rw [gl, h3]; norm_num

end Six


/-! ### Exercise 7 -/

section Seven

abbrev K2 := ZMod 2
abbrev V3 := Fin 3 → ZMod 2
abbrev M3 := Matrix (Fin 3) (Fin 3) (ZMod 2)

def e100 : V3 := ![1,0,0]
def l1 : Finset V3 := {![0,1,0], ![0,0,1], ![0,1,1]}
def l2 : Finset V3 := {![1,1,0], ![0,0,1], ![1,1,1]}
def l3 : Finset V3 := {![1,0,1], ![0,1,0], ![1,1,1]}
def l4 : Finset V3 := {![1,1,0], ![1,0,1], ![0,1,1]}
def Ma : M3 := !![1,1,0; 0,1,0; 0,1,1]
def Mb : M3 := !![1,1,1; 0,1,1; 0,0,1]

abbrev CondA (M : M3) : Prop :=
  M *ᵥ e100 = e100 ∧ l1.image (M *ᵥ ·) = l2 ∧ l2.image (M *ᵥ ·) = l1 ∧
    l3.image (M *ᵥ ·) = l3 ∧ l4.image (M *ᵥ ·) = l4
abbrev CondB (M : M3) : Prop :=
  M *ᵥ e100 = e100 ∧ l1.image (M *ᵥ ·) = l2 ∧ l2.image (M *ᵥ ·) = l3 ∧
    l3.image (M *ᵥ ·) = l4 ∧ l4.image (M *ᵥ ·) = l1

lemma eta3 (M : M3) : M = !![M 0 0, M 0 1, M 0 2; M 1 0, M 1 1, M 1 2; M 2 0, M 2 1, M 2 2] :=
  Matrix.eta_fin_three M

lemma col_one (M : M3) (h : M *ᵥ e100 = e100) : M 0 0 = 1 ∧ M 1 0 = 0 ∧ M 2 0 = 0 := by
  have : ∀ i, M i 0 = e100 i := by
    intro i
    have := congrFun h i
    simpa [e100, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  exact ⟨this 0, this 1, this 2⟩

lemma uniqueA : ∀ b c e f h i : ZMod 2,
    CondA !![1,b,c; 0,e,f; 0,h,i] → !![1,b,c; 0,e,f; 0,h,i] = Ma := by decide +kernel
lemma uniqueB : ∀ b c e f h i : ZMod 2,
    CondB !![1,b,c; 0,e,f; 0,h,i] → !![1,b,c; 0,e,f; 0,h,i] = Mb := by decide +kernel

def gA : GL (Fin 3) (ZMod 2) := ⟨Ma, !![1,1,0; 0,1,0; 0,1,1], by decide, by decide⟩
def gB : GL (Fin 3) (ZMod 2) := ⟨Mb, !![1,1,0; 0,1,1; 0,0,1], by decide, by decide⟩

def words (a b : GL (Fin 3) (ZMod 2)) : List (GL (Fin 3) (ZMod 2)) :=
  [1, 1 * a, 1 * b, 1 * a * b, 1 * b * a, 1 * b * b, 1 * a * b * a, 1 * a * b * b, 1 * b * a * b, 1 * b * b * a, 1 * b * b * b, 1 * a * b * a * b, 1 * a * b * b * a, 1 * a * b * b * b, 1 * b * a * b * b, 1 * b * b * a * b, 1 * a * b * a * b * b, 1 * a * b * b * a * b, 1 * b * a * b * b * a, 1 * b * a * b * b * b, 1 * b * b * a * b * b, 1 * a * b * a * b * b * a, 1 * a * b * a * b * b * b, 1 * a * b * b * a * b * b]

def mats : List M3 :=
  [!![1,0,0; 0,1,0; 0,0,1], !![1,1,0; 0,1,0; 0,1,1], !![1,1,1; 0,1,1; 0,0,1], !![1,0,0; 0,1,1; 0,1,0], !![1,1,1; 0,0,1; 0,1,1], !![1,0,1; 0,1,0; 0,0,1], !![1,1,0; 0,0,1; 0,1,0], !![1,1,1; 0,1,0; 0,1,1], !![1,0,1; 0,0,1; 0,1,0], !![1,0,1; 0,1,0; 0,1,1], !![1,1,0; 0,1,1; 0,0,1], !![1,0,0; 0,0,1; 0,1,1], !![1,1,1; 0,1,0; 0,0,1], !![1,0,1; 0,1,1; 0,1,0], !![1,1,0; 0,0,1; 0,1,1], !![1,1,0; 0,1,1; 0,1,0], !![1,1,1; 0,0,1; 0,1,0], !![1,0,1; 0,1,1; 0,0,1], !![1,0,0; 0,1,1; 0,0,1], !![1,0,0; 0,0,1; 0,1,0], !![1,0,0; 0,1,0; 0,1,1], !![1,1,1; 0,1,1; 0,1,0], !![1,0,1; 0,0,1; 0,1,1], !![1,1,0; 0,1,0; 0,0,1]]

lemma words_val : (words gA gB).map Units.val = mats := by
  simp only [words, List.map_cons, List.map_nil, Units.val_mul, Units.val_one, gA, gB, Ma, Mb]
  simp [mats, Matrix.one_fin_three, CharTwo.add_self_eq_zero]
  decide

lemma words_cover : ∀ b c e f h i : ZMod 2,
    Matrix.det !![1,b,c; 0,e,f; 0,h,i] ≠ 0 → !![1,b,c; 0,e,f; 0,h,i] ∈ mats := by
  decide +kernel

lemma mats_fix : ∀ M ∈ mats, M *ᵥ e100 = e100 := by decide +kernel

lemma words_fix : ∀ g ∈ words gA gB, g.val *ᵥ e100 = e100 := fun _ hg =>
  mats_fix _ (words_val ▸ List.mem_map_of_mem hg)
lemma words_nodup : ((words gA gB).map Units.val).Nodup := by
  rw [words_val]; decide +kernel
lemma words_len : ((words gA gB).map Units.val).length = 24 := by
  rw [words_val]; rfl

/-- x.grp.linear.projective-space.07.solution -/
theorem s07 :
    (CondA Ma ∧ CondB Mb) ∧
    (∀ g : GL (Fin 3) (ZMod 2), CondA g.val ↔ g = gA) ∧
    (∀ g : GL (Fin 3) (ZMod 2), CondB g.val ↔ g = gB) ∧
    (gA.val = Ma ∧ gB.val = Mb) ∧
    (l1 = Finset.univ.filter (fun x : V3 => x ≠ 0 ∧ ![1,0,0] ⬝ᵥ x = 0) ∧
     l2 = Finset.univ.filter (fun x : V3 => x ≠ 0 ∧ ![1,1,0] ⬝ᵥ x = 0) ∧
     l3 = Finset.univ.filter (fun x : V3 => x ≠ 0 ∧ ![1,0,1] ⬝ᵥ x = 0) ∧
     l4 = Finset.univ.filter (fun x : V3 => x ≠ 0 ∧ ![1,1,1] ⬝ᵥ x = 0)) ∧
    (∀ (g : GL (Fin 3) (ZMod 2)) (f x : V3),
      f ⬝ᵥ x = (f ᵥ* (g⁻¹ : GL (Fin 3) (ZMod 2)).val) ⬝ᵥ (g.val *ᵥ x)) ∧
    Subgroup.closure {gA, gB} = stabilizer (GL (Fin 3) (ZMod 2)) e100 ∧
    Nat.card (stabilizer (GL (Fin 3) (ZMod 2)) e100) = 24 := by
  have ha : CondA Ma := by decide +kernel
  have hb : CondB Mb := by decide +kernel
  have stab : ∀ g : GL (Fin 3) (ZMod 2), g.val *ᵥ e100 = e100 → g ∈ words gA gB := by
    intro g h
    obtain ⟨c0, c1, c2⟩ := col_one g.val h
    have e := eta3 g.val
    rw [c0, c1, c2] at e
    have d : Matrix.det g.val ≠ 0 := by
      exact ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
    rw [e] at d
    have := words_cover _ _ _ _ _ _ d
    rw [← e, ← words_val] at this
    obtain ⟨g', hg', he⟩ := List.mem_map.mp this
    rwa [Units.ext he] at hg'
  have cl : ∀ g ∈ words gA gB, g ∈ Subgroup.closure ({gA, gB} : Set (GL (Fin 3) (ZMod 2))) := by
    intro g hg
    have a : gA ∈ Subgroup.closure ({gA, gB} : Set (GL (Fin 3) (ZMod 2))) :=
      Subgroup.subset_closure (.inl rfl)
    have b : gB ∈ Subgroup.closure ({gA, gB} : Set (GL (Fin 3) (ZMod 2))) :=
      Subgroup.subset_closure (.inr rfl)
    simp only [words, List.mem_cons, List.not_mem_nil, or_false] at hg
    repeat' rcases hg with rfl | hg
    all_goals repeat' first
      | exact a
      | exact b
      | exact one_mem _
      | apply mul_mem
  have uniq : ∀ (C : M3 → Prop) (N : GL (Fin 3) (ZMod 2)), C N.val →
      (∀ M, C M → M *ᵥ e100 = e100) →
      (∀ b c e f h i : ZMod 2, C !![1,b,c; 0,e,f; 0,h,i] → !![1,b,c; 0,e,f; 0,h,i] = N.val) →
      ∀ g : GL (Fin 3) (ZMod 2), C g.val ↔ g = N := by
    intro C N hN hfix hu g
    constructor
    · intro h
      obtain ⟨c0, c1, c2⟩ := col_one g.val (hfix _ h)
      have e := eta3 g.val
      rw [c0, c1, c2] at e
      rw [e] at h
      have := hu _ _ _ _ _ _ h
      rw [← e] at this
      exact Units.ext this
    · rintro rfl; exact hN
  refine ⟨⟨ha, hb⟩, uniq CondA gA ha (fun _ h => h.1) uniqueA,
    uniq CondB gB hb (fun _ h => h.1) uniqueB, ⟨rfl, rfl⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_, ?_, ?_⟩
  · intro g f x
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Units.val_mul]
    simp
  · apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact ha.1
      · exact hb.1
    · intro g hg
      exact cl g (stab g hg)
  · have e : ∀ g, g ∈ stabilizer (GL (Fin 3) (ZMod 2)) e100 ↔ g ∈ (words gA gB).toFinset := by
      intro g
      rw [List.mem_toFinset]
      exact ⟨stab g, words_fix g⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card, Fintype.card_coe,
      List.toFinset_card_of_nodup (List.Nodup.of_map _ words_nodup), ← List.length_map (f := Units.val),
      words_len]

end Seven


/-! ### Exercise 8 -/

section Eight

theorem average {G X : Type*} [Group G] [Fintype G] [Finite X] [MulAction G X]
    (h2 : IsMultiplyPretransitive G X 2) (hX : 2 ≤ Nat.card X) :
    ∑ g : G, Nat.card (fixedBy X g) = Nat.card G ∧
    ∑ g : G, (Nat.card (fixedBy X g))^2 = 2 * Nat.card G := by
  classical
  have _ := Fintype.ofFinite X
  have two : ∀ {a b c d : X}, a ≠ b → c ≠ d → ∃ g : G, g • a = c ∧ g • b = d := by
    intro a b c d hab hcd
    exact is_two_pretransitive_iff.mp h2 hab hcd
  obtain ⟨u, v, uv⟩ : ∃ u v : X, u ≠ v := by
    have : 1 < Fintype.card X := by rw [← Nat.card_eq_fintype_card]; omega
    exact Fintype.one_lt_card_iff.mp this
  have trans : ∀ a b : X, ∃ g : G, g • a = b := by
    intro a b
    obtain ⟨a', ha⟩ : ∃ a', a ≠ a' := by
      by_cases h : a = u
      · exact ⟨v, h ▸ uv⟩
      · exact ⟨u, h⟩
    obtain ⟨b', hb⟩ : ∃ b', b ≠ b' := by
      by_cases h : b = u
      · exact ⟨v, h ▸ uv⟩
      · exact ⟨u, h⟩
    obtain ⟨g, hg, _⟩ := two ha hb
    exact ⟨g, hg⟩
  have burn : ∀ (Y : Type _) [MulAction G Y] [Finite Y],
      ∑ g : G, Nat.card (fixedBy Y g) =
        Nat.card (orbitRel.Quotient G Y) * Nat.card G := by
    intro Y _ _
    have _ := Fintype.ofFinite Y
    have _ := Fintype.ofFinite (orbitRel.Quotient G Y)
    simp only [Nat.card_eq_fintype_card]
    exact sum_card_fixedBy_eq_card_orbits_mul_card_group G Y
  constructor
  · rw [burn X]
    have : Nat.card (orbitRel.Quotient G X) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk _ u⟩⟩
      induction p using Quotient.inductionOn with
      | _ a =>
        induction q using Quotient.inductionOn with
        | _ b => exact Quotient.sound (orbitRel_apply.mpr (mem_orbit_iff.mpr (trans b a)))
    rw [this, one_mul]
  · have sq : ∀ g : G, (Nat.card (fixedBy X g))^2 = Nat.card (fixedBy (X × X) g) := by
      intro g
      rw [sq, ← Nat.card_prod]
      exact Nat.card_congr
        { toFun := fun p => ⟨(p.1.val, p.2.val), Prod.ext p.1.property p.2.property⟩
          invFun := fun p => (⟨p.val.1, congrArg Prod.fst p.property⟩,
            ⟨p.val.2, congrArg Prod.snd p.property⟩)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Finset.sum_congr rfl fun g _ => sq g, burn (X × X)]
    congr 1
    let f : orbitRel.Quotient G (X × X) → Bool := Quotient.lift
      (fun p : X × X => decide (p.1 = p.2))
      (fun p q h => by
        obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp h)
        subst hg
        simp [(MulAction.injective g).eq_iff])
    have hf : Function.Bijective f := by
      constructor
      · intro x y
        induction x using Quotient.inductionOn with
        | _ a =>
          induction y using Quotient.inductionOn with
          | _ b =>
            intro h
            change decide (a.1 = a.2) = decide (b.1 = b.2) at h
            apply Quotient.sound
            apply orbitRel_apply.mpr
            apply mem_orbit_iff.mpr
            obtain ⟨a1, a2⟩ := a
            obtain ⟨b1, b2⟩ := b
            simp only [decide_eq_decide] at h
            by_cases ha : a1 = a2
            · have hb := h.mp ha
              subst ha hb
              obtain ⟨g, hg⟩ := trans b1 a1
              exact ⟨g, Prod.ext hg hg⟩
            · have hb : b1 ≠ b2 := mt h.mpr ha
              obtain ⟨g, hg, hg'⟩ := two hb ha
              exact ⟨g, Prod.ext hg hg'⟩
      · intro z
        cases z
        · exact ⟨Quotient.mk _ (u, v), show decide (u = v) = false by simp [uv]⟩
        · exact ⟨Quotient.mk _ (u, u), show decide (u = u) = true by simp⟩
    rw [Nat.card_congr (Equiv.ofBijective f hf)]
    simp

def bits : List (ZMod 2) := [0, 1]

def allM : List M3 :=
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c =>
  bits.flatMap fun d => bits.flatMap fun e => bits.flatMap fun f =>
  bits.flatMap fun g => bits.flatMap fun h => bits.map fun i => !![a,b,c; d,e,f; g,h,i]

lemma mem_bits (x : ZMod 2) : x ∈ bits := by revert x; decide

lemma mem_allM (M : M3) : M ∈ allM := by
  rw [eta3 M]
  simp only [allM, List.mem_flatMap, List.mem_map]
  exact ⟨_, mem_bits _, _, mem_bits _, _, mem_bits _, _, mem_bits _, _, mem_bits _,
    _, mem_bits _, _, mem_bits _, _, mem_bits _, _, mem_bits _, rfl⟩

def code (M : M3) : ℕ :=
  (M 0 0).val * 256 + (M 0 1).val * 128 + (M 0 2).val * 64 + (M 1 0).val * 32 +
  (M 1 1).val * 16 + (M 1 2).val * 8 + (M 2 0).val * 4 + (M 2 1).val * 2 + (M 2 2).val

lemma allM_code : allM.map code = List.range 512 := by decide +kernel

lemma allM_nodup : allM.Nodup := List.Nodup.of_map code (allM_code ▸ List.nodup_range)

lemma count_gl (P : M3 → Prop) [DecidablePred P] (n : ℕ)
    (h : (allM.filter (fun M => decide (M.det ≠ 0 ∧ P M))).length = n) :
    Nat.card {g : GL (Fin 3) (ZMod 2) // P g.val} = n := by
  have e : {g : GL (Fin 3) (ZMod 2) // P g.val} ≃
      {M // M ∈ (allM.filter (fun M => decide (M.det ≠ 0 ∧ P M))).toFinset} :=
    { toFun := fun g => ⟨g.val.val, by
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_iff]
        exact ⟨mem_allM _, ((Matrix.isUnit_iff_isUnit_det _).mp g.val.isUnit).ne_zero, g.property⟩⟩
      invFun := fun M => by
        have h := M.property
        rw [List.mem_toFinset, List.mem_filter, decide_eq_true_iff] at h
        exact ⟨GeneralLinearGroup.mkOfDetNeZero M.val h.2.1, h.2.2⟩
      left_inv := fun g => Subtype.ext (Units.ext rfl)
      right_inv := fun M => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (allM_nodup.filter _), h]

def fx (M : M3) : ℕ := (Finset.univ.filter (fun v : V3 => v ≠ 0 ∧ M *ᵥ v = v)).card

lemma fixed_card (g : GL (Fin 3) (ZMod 2)) :
    Nat.card {v : Plane.P // Shared.perm g v = v} = fx g.val := by
  have e : {v : Plane.P // Shared.perm g v = v} ≃ {v : V3 // v ≠ 0 ∧ g.val *ᵥ v = v} :=
    { toFun := fun v => ⟨v.val.val, v.val.property, congrArg Subtype.val v.property⟩
      invFun := fun v => ⟨⟨v.val, v.property.1⟩, Subtype.ext v.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, fx]
  exact Fintype.card_subtype _

abbrev Cls (M : M3) : Prop :=
  M.det ≠ 0 →
    (M = 1 ∧ fx M = 7) ∨ (M ≠ 1 ∧ M^2 = 1 ∧ fx M = 3) ∨ (M ≠ 1 ∧ M^3 = 1 ∧ fx M = 1) ∨
    (M^2 ≠ 1 ∧ M^4 = 1 ∧ fx M = 1) ∨ (M ≠ 1 ∧ M^7 = 1 ∧ fx M = 0)

lemma types000 : ∀ d e f g h i : ZMod 2, Cls !![0,0,0; d,e,f; g,h,i] := by decide +kernel
lemma types001 : ∀ d e f g h i : ZMod 2, Cls !![0,0,1; d,e,f; g,h,i] := by decide +kernel
lemma types010 : ∀ d e f g h i : ZMod 2, Cls !![0,1,0; d,e,f; g,h,i] := by decide +kernel
lemma types011 : ∀ d e f g h i : ZMod 2, Cls !![0,1,1; d,e,f; g,h,i] := by decide +kernel
lemma types100 : ∀ d e f g h i : ZMod 2, Cls !![1,0,0; d,e,f; g,h,i] := by decide +kernel
lemma types101 : ∀ d e f g h i : ZMod 2, Cls !![1,0,1; d,e,f; g,h,i] := by decide +kernel
lemma types110 : ∀ d e f g h i : ZMod 2, Cls !![1,1,0; d,e,f; g,h,i] := by decide +kernel
lemma types111 : ∀ d e f g h i : ZMod 2, Cls !![1,1,1; d,e,f; g,h,i] := by decide +kernel

lemma two_cases (P : ZMod 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ x, P x := fun x => by
  have : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  rcases this x with rfl | rfl
  exacts [h0, h1]

lemma types : ∀ a b c d e f g h i : ZMod 2, Cls !![a,b,c; d,e,f; g,h,i] := by
  intro a b c
  revert c
  revert b
  revert a
  refine two_cases _ (two_cases _ (two_cases _ types000 types001) (two_cases _ types010 types011))
    (two_cases _ (two_cases _ types100 types101) (two_cases _ types110 types111))

lemma types' (M : M3) (h : M.det ≠ 0) :
    (M = 1 ∧ fx M = 7) ∨ (M ≠ 1 ∧ M^2 = 1 ∧ fx M = 3) ∨ (M ≠ 1 ∧ M^3 = 1 ∧ fx M = 1) ∨
    (M^2 ≠ 1 ∧ M^4 = 1 ∧ fx M = 1) ∨ (M ≠ 1 ∧ M^7 = 1 ∧ fx M = 0) := by
  have e := eta3 M
  rw [e] at h ⊢
  exact types _ _ _ _ _ _ _ _ _ h

/-- x.grp.linear.projective-space.08.solution -/
theorem s08 :
    (∀ (G X : Type*) [Group G] [Fintype G] [Finite X] [MulAction G X],
      IsMultiplyPretransitive G X 2 → 2 ≤ Nat.card X →
      ∑ g : G, Nat.card (fixedBy X g) = Nat.card G ∧
      ∑ g : G, (Nat.card (fixedBy X g))^2 = 2 * Nat.card G) ∧
    (Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧
      Nat.card {g : GL (Fin 3) (ZMod 2) // Nat.card {v : Plane.P // Shared.perm g v = v} = 7} = 1 ∧
      Nat.card {g : GL (Fin 3) (ZMod 2) // Nat.card {v : Plane.P // Shared.perm g v = v} = 3} = 21 ∧
      Nat.card {g : GL (Fin 3) (ZMod 2) // Nat.card {v : Plane.P // Shared.perm g v = v} = 1} = 98 ∧
      Nat.card {g : GL (Fin 3) (ZMod 2) // Nat.card {v : Plane.P // Shared.perm g v = v} = 0} = 48) := by
  refine ⟨fun G X _ _ _ _ h2 hX => average h2 hX, Shared.order, ?_⟩
  have key : ∀ k n : ℕ, (allM.filter (fun M => decide (M.det ≠ 0 ∧ fx M = k))).length = n →
      Nat.card {g : GL (Fin 3) (ZMod 2) // Nat.card {v : Plane.P // Shared.perm g v = v} = k} = n := by
    intro k n h
    rw [← count_gl (fun M => fx M = k) n h]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by rw [fixed_card])
  exact ⟨key 7 1 (by decide +kernel), key 3 21 (by decide +kernel), key 1 98 (by decide +kernel),
    key 0 48 (by decide +kernel)⟩

end Eight

/-! ### Exercise 9 -/

section Nine

lemma orderOf_perm (g : GL (Fin 3) (ZMod 2)) : orderOf (Shared.perm g) = orderOf g := by
  rw [← orderOf_injective Shared.action Shared.faithful g, ← Subgroup.orderOf_coe]
  rfl

lemma ord (g : GL (Fin 3) (ZMod 2)) :
    (orderOf g = 1 ↔ g.val = 1) ∧ (orderOf g = 2 ↔ g.val ≠ 1 ∧ g.val^2 = 1) ∧
    (orderOf g = 3 ↔ g.val ≠ 1 ∧ g.val^3 = 1) ∧ (orderOf g = 4 ↔ g.val^2 ≠ 1 ∧ g.val^4 = 1) ∧
    (orderOf g = 7 ↔ g.val ≠ 1 ∧ g.val^7 = 1) := by
  have one : g = 1 ↔ g.val = 1 := Units.val_eq_one.symm
  have pw : ∀ n : ℕ, g^n = 1 ↔ g.val^n = 1 := fun n => by
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one]
  have prime : ∀ p : ℕ, p.Prime → (orderOf g = p ↔ g.val ≠ 1 ∧ g.val^p = 1) := by
    intro p hp
    have _ : Fact p.Prime := ⟨hp⟩
    rw [orderOf_eq_prime_iff, pw, Ne, one, and_comm]
  refine ⟨by rw [orderOf_eq_one_iff, one], prime 2 Nat.prime_two, prime 3 Nat.prime_three, ?_,
    prime 7 (by norm_num)⟩
  constructor
  · intro h
    refine ⟨fun c => ?_, (pw 4).mp (h ▸ pow_orderOf_eq_one g)⟩
    have := orderOf_dvd_of_pow_eq_one ((pw 2).mpr c)
    rw [h] at this
    norm_num at this
  · rintro ⟨h2, h4⟩
    have := orderOf_eq_prime_pow (p := 2) (n := 1) (x := g) (by simpa [pw] using h2)
      (by simpa [pw] using h4)
    simpa using this

lemma shape (σ : Equiv.Perm Plane.P) (fix m : ℕ)
    (hf : Nat.card {v : Plane.P // σ v = v} = fix) (hm : orderOf σ = m) :
    σ.cycleType.sum = 7 - fix ∧ σ.cycleType.lcm = m ∧ (∀ k ∈ σ.cycleType, 2 ≤ k ∧ k ∣ m) := by
  classical
  refine ⟨?_, by rw [Equiv.Perm.lcm_cycleType, hm], fun k hk =>
    ⟨Equiv.Perm.two_le_of_mem_cycleType hk, hm ▸ Equiv.Perm.dvd_of_mem_cycleType hk⟩⟩
  have c : Fintype.card Plane.P = 7 := by rw [← Nat.card_eq_fintype_card, Plane.points]
  have supp : σ.supportFinset = (Finset.univ.filter (fun v => σ v = v))ᶜ := by
    ext v; rw [Finset.mem_compl, Finset.mem_filter_univ]
    exact Equiv.Perm.mem_supportFinset_iff
  rw [Equiv.Perm.sum_cycleType, supp, Finset.card_compl, c, ← hf,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma prime_shape (s : Multiset ℕ) (p k : ℕ) (hp : p.Prime) (h : ∀ x ∈ s, 2 ≤ x ∧ x ∣ p)
    (hs : s.sum = k * p) : s = Multiset.replicate k p := by
  have a : s = Multiset.replicate s.card p := by
    refine Multiset.eq_replicate_card.mpr fun x hx => ?_
    obtain ⟨h2, hd⟩ := h x hx
    exact ((Nat.dvd_prime hp).mp hd).resolve_left (by omega)
  have : s.card * p = k * p := by
    rw [← hs]
    conv => rhs; rw [a]
    simp
  rw [a, Nat.eq_of_mul_eq_mul_right hp.pos this]

lemma four_shape (s : Multiset ℕ) (h : ∀ x ∈ s, 2 ≤ x ∧ x ∣ 4) (hs : s.sum = 6)
    (hl : s.lcm = 4) : s = {4, 2} := by
  have m : ∀ x ∈ s, x = 2 ∨ x = 4 := by
    intro x hx
    obtain ⟨h2, hd⟩ := h x hx
    have : x ≤ 4 := Nat.le_of_dvd (by norm_num) hd
    interval_cases x
    · exact .inl rfl
    · norm_num at hd
    · exact .inr rfl
  have has : 4 ∈ s := by
    by_contra c
    have : s.lcm ∣ 2 := Multiset.lcm_dvd.mpr fun x hx => by
      rcases m x hx with rfl | rfl
      · rfl
      · exact (c hx).elim
    rw [hl] at this
    norm_num at this
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem has
  have ht : t.sum = 2 := by simp at hs; omega
  have : t = Multiset.replicate 1 2 := by
    refine prime_shape t 2 1 Nat.prime_two (fun x hx => ?_) (by simpa using ht)
    have x2 : x ≤ 2 := ht ▸ Multiset.le_sum_of_mem hx
    have := (h x (Multiset.mem_cons_of_mem hx)).1
    have : x = 2 := by omega
    subst this; exact ⟨le_rfl, dvd_rfl⟩
  rw [this]; rfl

/-- The table: order, cycle type and number of fixed points of every element. -/
lemma table (g : GL (Fin 3) (ZMod 2)) :
    let n := Nat.card {v : Plane.P // Shared.perm g v = v}
    let c := (Shared.perm g).cycleType
    (orderOf g = 1 ∧ c = 0 ∧ n = 7) ∨ (orderOf g = 2 ∧ c = {2, 2} ∧ n = 3) ∨
    (orderOf g = 3 ∧ c = {3, 3} ∧ n = 1) ∨ (orderOf g = 4 ∧ c = {4, 2} ∧ n = 1) ∨
    (orderOf g = 7 ∧ c = {7} ∧ n = 0) := by
  intro n c
  have d : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  have hn : n = fx g.val := fixed_card g
  have sh : ∀ m, orderOf g = m →
      c.sum = 7 - n ∧ c.lcm = m ∧ (∀ k ∈ c, 2 ≤ k ∧ k ∣ m) := fun m h =>
    shape _ n m rfl ((orderOf_perm g).trans h)
  obtain ⟨o1, o2, o3, o4, o7⟩ := ord g
  rcases types' g.val d with ⟨h, f⟩ | ⟨h, h', f⟩ | ⟨h, h', f⟩ | ⟨h, h', f⟩ | ⟨h, h', f⟩ <;>
    rw [← hn] at f
  · have o := o1.mpr h
    refine .inl ⟨o, ?_, f⟩
    apply Equiv.Perm.cycleType_eq_zero.mpr
    rw [← orderOf_eq_one_iff, orderOf_perm, o]
  · have o := o2.mpr ⟨h, h'⟩
    obtain ⟨s, _, m⟩ := sh 2 o
    refine .inr (.inl ⟨o, ?_, f⟩)
    exact prime_shape c 2 2 Nat.prime_two m (by rw [s, f])
  · have o := o3.mpr ⟨h, h'⟩
    obtain ⟨s, _, m⟩ := sh 3 o
    refine .inr (.inr (.inl ⟨o, ?_, f⟩))
    exact prime_shape c 3 2 Nat.prime_three m (by rw [s, f])
  · have o := o4.mpr ⟨h, h'⟩
    obtain ⟨s, l, m⟩ := sh 4 o
    refine .inr (.inr (.inr (.inl ⟨o, ?_, f⟩)))
    exact four_shape c m (by rw [s, f]) l
  · have o := o7.mpr ⟨h, h'⟩
    obtain ⟨s, _, m⟩ := sh 7 o
    refine .inr (.inr (.inr (.inr ⟨o, ?_, f⟩)))
    exact prime_shape c 7 1 (by norm_num) m (by rw [s, f])

def J : M3 := !![1,1,0; 0,1,1; 0,0,1]

def basisOf (N : M3) (v : V3) : M3 :=
  Matrix.of fun i j => ![(N *ᵥ (N *ᵥ v)) i, (N *ᵥ v) i, v i] j

lemma conj4 : ∀ a b c d e f g h i : ZMod 2,
    let M : M3 := !![a,b,c; d,e,f; g,h,i]
    M^2 ≠ 1 → M^4 = 1 → ∃ v ∈ [![1,0,0], ![0,1,0], ![0,0,1]],
      (basisOf (M - 1) v).det ≠ 0 ∧ basisOf (M - 1) v * J = M * basisOf (M - 1) v := by
  decide +kernel

/-- x.grp.linear.projective-space.09.solution -/
theorem s09 :
    (∀ g : GL (Fin 3) (ZMod 2),
      let n := Nat.card {v : Plane.P // Shared.perm g v = v}
      let c := (Shared.perm g).cycleType
      (orderOf g = 1 ∧ c = 0 ∧ n = 7) ∨ (orderOf g = 2 ∧ c = {2, 2} ∧ n = 3) ∨
      (orderOf g = 3 ∧ c = {3, 3} ∧ n = 1) ∨ (orderOf g = 4 ∧ c = {4, 2} ∧ n = 1) ∨
      (orderOf g = 7 ∧ c = {7} ∧ n = 0)) ∧
    Nat.card {g : GL (Fin 3) (ZMod 2) // orderOf g = 1} = 1 ∧
    Nat.card {g : GL (Fin 3) (ZMod 2) // orderOf g = 2} = 21 ∧
    Nat.card {g : GL (Fin 3) (ZMod 2) // orderOf g = 3} = 56 ∧
    Nat.card {g : GL (Fin 3) (ZMod 2) // orderOf g = 4} = 42 ∧
    Nat.card {g : GL (Fin 3) (ZMod 2) // orderOf g = 7} = 48 ∧
    Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧
    (∃ j : GL (Fin 3) (ZMod 2), j.val = J ∧ ∀ g : GL (Fin 3) (ZMod 2),
      orderOf g = 4 → IsConj j g) := by
  have key : ∀ (k n : ℕ) (P : M3 → Prop) [DecidablePred P],
      (∀ g : GL (Fin 3) (ZMod 2), orderOf g = k ↔ P g.val) →
      (allM.filter (fun M => decide (M.det ≠ 0 ∧ P M))).length = n →
      Nat.card {g : GL (Fin 3) (ZMod 2) // orderOf g = k} = n := by
    intro k n P _ hP h
    rw [← count_gl P n h]
    exact Nat.card_congr (Equiv.subtypeEquivRight hP)
  refine ⟨table, key 1 1 (fun M => M = 1) (fun g => (ord g).1) (by decide +kernel),
    key 2 21 (fun M => M ≠ 1 ∧ M^2 = 1) (fun g => (ord g).2.1) (by decide +kernel),
    key 3 56 (fun M => M ≠ 1 ∧ M^3 = 1) (fun g => (ord g).2.2.1) (by decide +kernel),
    key 4 42 (fun M => M^2 ≠ 1 ∧ M^4 = 1) (fun g => (ord g).2.2.2.1) (by decide +kernel),
    key 7 48 (fun M => M ≠ 1 ∧ M^7 = 1) (fun g => (ord g).2.2.2.2) (by decide +kernel),
    Shared.order, ⟨J, !![1,1,1; 0,1,1; 0,0,1], by decide, by decide⟩, rfl, fun g hg => ?_⟩
  obtain ⟨h2, h4⟩ := (ord g).2.2.2.1.mp hg
  have e := eta3 g.val
  rw [e] at h2 h4
  obtain ⟨v, _, d, h⟩ := conj4 _ _ _ _ _ _ _ _ _ h2 h4
  rw [← e] at h d
  refine isConj_iff.mpr ⟨GeneralLinearGroup.mkOfDetNeZero _ d, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  exact Units.ext h

end Nine


/-! ### Exercise 10 -/

section Ten

lemma involution_sign {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (k : ℕ)
    (h : σ^2 = 1) (hs : σ.supportFinset.card = 2 * k) :
    σ.cycleType = Multiset.replicate k 2 ∧ Equiv.Perm.sign σ = (-1)^k := by
  have c : σ.cycleType = Multiset.replicate k 2 := by
    refine prime_shape _ 2 k Nat.prime_two (fun x hx => ?_) ?_
    · exact ⟨Equiv.Perm.two_le_of_mem_cycleType hx,
        (Equiv.Perm.dvd_of_mem_cycleType hx).trans (orderOf_dvd_of_pow_eq_one h)⟩
    · rw [Equiv.Perm.sum_cycleType, hs, mul_comm]
  refine ⟨c, ?_⟩
  rw [Equiv.Perm.sign_of_cycleType, c]
  simp only [Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul]
  rw [show k * 2 + k = 2 * k + k by ring, pow_add, pow_mul]
  simp

lemma z3neg : ∀ a : ZMod 3, a = -a → a = 0 := by decide

variable (m : ℕ)

def dvec : Fin (m+1) → ZMod 3 := Fin.snoc (fun _ => 1) (-1)

def dg : GL (Fin (m+1)) (ZMod 3) :=
  ⟨Matrix.diagonal (dvec m), Matrix.diagonal (dvec m),
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i
      induction i using Fin.lastCases <;> simp [dvec] ,
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i
      induction i using Fin.lastCases <;> simp [dvec]⟩

lemma dg_sq : dg m ^ 2 = 1 := by
  rw [sq]; exact Units.ext (dg m).val_inv

lemma dg_snoc (w : Fin m → ZMod 3) (t : ZMod 3) :
    (dg m).val *ᵥ (Fin.snoc w t : Fin (m+1) → ZMod 3) = Fin.snoc w (-t) := by
  funext i
  change (Matrix.diagonal (dvec m) *ᵥ (Fin.snoc w t : Fin (m+1) → ZMod 3)) i = _
  rw [Matrix.mulVec_diagonal]
  induction i using Fin.lastCases <;> simp [dvec]

lemma snoc_smul (a t : ZMod 3) (w : Fin m → ZMod 3) :
    a • (Fin.snoc w t : Fin (m+1) → ZMod 3) = Fin.snoc (a • w) (a * t) := by
  funext i
  induction i using Fin.lastCases <;> simp

lemma dg_support [Fintype (ℙ (ZMod 3) (Fin (m+1) → ZMod 3))]
    [DecidableEq (ℙ (ZMod 3) (Fin (m+1) → ZMod 3))] :
    (MulAction.toPerm (dg m) :
      Equiv.Perm (ℙ (ZMod 3) (Fin (m+1) → ZMod 3))).supportFinset.card = 3^m - 1 := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set σ : Equiv.Perm (ℙ (ZMod 3) (Fin (m+1) → ZMod 3)) := MulAction.toPerm (dg m) with hσ
  have ne : ∀ (w : Fin m → ZMod 3), (Fin.snoc w 1 : Fin (m+1) → ZMod 3) ≠ 0 := by
    intro w h
    have := congrFun h (Fin.last m)
    simp at this
  have act : ∀ (v : Fin (m+1) → ZMod 3) (hv : v ≠ 0), σ (mk _ v hv) = mk _ v hv ↔
      ∃ a : ZMod 3, a • v = (dg m).val *ᵥ v := by
    intro v hv
    change dg m • (mk _ v hv : ℙ (ZMod 3) (Fin (m+1) → ZMod 3)) = mk _ v hv ↔ _
    rw [act_mk _ _ hv (mulVec_ne _ hv), mk_eq_mk_iff']
  have mem : ∀ w : {w : Fin m → ZMod 3 // w ≠ 0},
      mk (ZMod 3) (Fin.snoc w.val 1 : Fin (m+1) → ZMod 3) (ne _) ∈ σ.supportFinset := by
    intro w
    refine Finset.mem_of_subset (fun _ h => h) ?_
    rw [← Finset.mem_coe]
    have : σ (mk _ (Fin.snoc w.val 1 : Fin (m+1) → ZMod 3) (ne _))
        ≠ mk _ (Fin.snoc w.val 1) (ne _) := by
      intro h
      obtain ⟨a, ha⟩ := (act _ _).mp h
      rw [dg_snoc, snoc_smul] at ha
      obtain ⟨h1, h2⟩ := Fin.snoc_inj.mp ha
      rw [mul_one] at h2
      apply w.property
      funext i
      have := congrFun h1 i
      rw [h2, neg_one_smul] at this
      exact z3neg _ this.symm
    exact Equiv.Perm.mem_supportFinset_iff.mpr this
  let f : {w : Fin m → ZMod 3 // w ≠ 0} → σ.supportFinset := fun w => ⟨_, mem w⟩
  have bij : Function.Bijective f := by
    constructor
    · intro w w' h
      have h' := congrArg Subtype.val h
      change mk _ _ _ = mk _ _ _ at h'
      rw [mk_eq_mk_iff'] at h'
      obtain ⟨a, ha⟩ := h'
      rw [snoc_smul] at ha
      obtain ⟨h1, h2⟩ := Fin.snoc_inj.mp ha
      rw [mul_one] at h2
      rw [h2, one_smul] at h1
      exact Subtype.ext h1.symm
    · rintro ⟨p, hp⟩
      have moved := Equiv.Perm.mem_supportFinset_iff.mp hp
      induction p using Projectivization.ind with
      | h v hv =>
        set t := v (Fin.last m) with ht
        set u : Fin m → ZMod 3 := Fin.init v with hu
        have ev : v = Fin.snoc u t := (Fin.snoc_init_self v).symm
        have t0 : t ≠ 0 := by
          intro c
          apply moved
          rw [act]
          refine ⟨1, ?_⟩
          rw [one_smul, ev, dg_snoc, c, neg_zero]
        have u0 : u ≠ 0 := by
          intro c
          apply moved
          rw [act]
          refine ⟨-1, ?_⟩
          rw [ev, dg_snoc, snoc_smul, c, smul_zero, neg_one_mul]
        have w0 : t⁻¹ • u ≠ 0 := smul_ne_zero (inv_ne_zero t0) u0
        refine ⟨⟨t⁻¹ • u, w0⟩, Subtype.ext ?_⟩
        change mk _ _ _ = mk _ v hv
        rw [mk_eq_mk_iff']
        refine ⟨t⁻¹, ?_⟩
        conv => lhs; rw [ev, snoc_smul, inv_mul_cancel₀ t0]
  rw [← Nat.card_eq_finsetCard, ← Nat.card_congr (Equiv.ofBijective f bij),
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp

lemma dg_sign [Fintype (ℙ (ZMod 3) (Fin (m+1) → ZMod 3))]
    [DecidableEq (ℙ (ZMod 3) (Fin (m+1) → ZMod 3))] (k : ℕ) (hk : 3^m - 1 = 2 * k) :
    let σ : Equiv.Perm (ℙ (ZMod 3) (Fin (m+1) → ZMod 3)) := MulAction.toPerm (dg m)
    σ.cycleType = Multiset.replicate k 2 ∧ Equiv.Perm.sign σ = (-1)^k := by
  intro σ
  refine involution_sign σ k ?_ ((dg_support m).trans hk)
  change (MulAction.toPermHom (GL (Fin (m+1)) (ZMod 3)) _ (dg m))^2 = 1
  rw [← map_pow, dg_sq, map_one]

lemma z3 : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = -1 := by decide

lemma pt_two (n : ℕ) (v w : Fin n → ZMod 2) (hv : v ≠ 0) (hw : w ≠ 0) :
    (mk (ZMod 2) v hv = mk (ZMod 2) w hw) ↔ v = w := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨a, ha⟩
    have one : ∀ a : (ZMod 2)ˣ, a = 1 := by decide
    rw [one a, one_smul] at ha
    exact ha.symm
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

/-- x.grp.linear.projective-space.10.solution -/
theorem s10 :
    (∀ (_ : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2))) (_ : DecidableEq (ℙ (ZMod 2) (Fin 3 → ZMod 2))),
      Nat.card (ℙ (ZMod 2) (Fin 3 → ZMod 2)) = 7 ∧
      ∀ g : GL (Fin 3) (ZMod 2), Equiv.Perm.sign
        (MulAction.toPerm g : Equiv.Perm (ℙ (ZMod 2) (Fin 3 → ZMod 2))) = 1) ∧
    (commutator (GL (Fin 3) (ZMod 2)) = ⊤ ∧ ∀ φ : GL (Fin 3) (ZMod 2) →* ℤˣ, φ = 1) ∧
    (∀ (_ : Fintype (ℙ (ZMod 2) (Fin 2 → ZMod 2))) (_ : DecidableEq (ℙ (ZMod 2) (Fin 2 → ZMod 2))),
      Nat.card (ℙ (ZMod 2) (Fin 2 → ZMod 2)) = 3 ∧
      ∃ g : GL (Fin 2) (ZMod 2), g.val = !![1,1;0,1] ∧
        (MulAction.toPerm g : Equiv.Perm (ℙ (ZMod 2) (Fin 2 → ZMod 2))).IsSwap ∧
        Equiv.Perm.sign
          (MulAction.toPerm g : Equiv.Perm (ℙ (ZMod 2) (Fin 2 → ZMod 2))) = -1) ∧
    (∀ (_ : Fintype (ℙ (ZMod 3) (Fin 3 → ZMod 3))) (_ : DecidableEq (ℙ (ZMod 3) (Fin 3 → ZMod 3))),
      Nat.card (ℙ (ZMod 3) (Fin 3 → ZMod 3)) = 13 ∧
      ∀ g : GL (Fin 3) (ZMod 3), Equiv.Perm.sign
        (MulAction.toPerm g : Equiv.Perm (ℙ (ZMod 3) (Fin 3 → ZMod 3))) = 1) ∧
    (∀ (_ : Fintype (ℙ (ZMod 3) (Fin 4 → ZMod 3))) (_ : DecidableEq (ℙ (ZMod 3) (Fin 4 → ZMod 3))),
      Nat.card (ℙ (ZMod 3) (Fin 4 → ZMod 3)) = 40 ∧
      ∃ g : GL (Fin 4) (ZMod 3), g.val = Matrix.diagonal ![1,1,1,2] ∧
        (MulAction.toPerm g :
          Equiv.Perm (ℙ (ZMod 3) (Fin 4 → ZMod 3))).cycleType = Multiset.replicate 13 2 ∧
        Equiv.Perm.sign
          (MulAction.toPerm g : Equiv.Perm (ℙ (ZMod 3) (Fin 4 → ZMod 3))) = -1) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have card : ∀ (p n : ℕ) [Fact p.Prime], Nat.card (ℙ (ZMod p) (Fin n → ZMod p))
      = ∑ i ∈ Finset.range n, p^i := by
    intro p n _
    rw [Projectivization.card_of_finrank (ZMod p) (Fin n → ZMod p) (n := n) (by simp),
      Nat.card_zmod]
  have perf : commutator (GL (Fin 3) (ZMod 2)) = ⊤ := by
    rw [(Astra.LinearTransvections1.Perfect.certificate 2 (ZMod 2)).2.1 (.inl (by omega))]
    exact MonoidHom.range_eq_top.mpr Triangles.certificate.2.2.2.2.2.2.1.2
  have triv : ∀ φ : GL (Fin 3) (ZMod 2) →* ℤˣ, φ = 1 := by
    intro φ
    ext g
    have := Group.Abelianization.commutator_le_ker φ (show g ∈ commutator _ by rw [perf]; trivial)
    rw [MonoidHom.mem_ker] at this
    rw [this]; rfl
  refine ⟨fun _ _ => ⟨?_, fun g => ?_⟩, ⟨perf, triv⟩, fun _ _ => ⟨?_, ?_⟩,
    fun _ _ => ⟨?_, fun g => ?_⟩, fun _ _ => ⟨?_, ?_⟩⟩
  · rw [card]; decide
  · have := triv (Equiv.Perm.sign.comp (MulAction.toPermHom (GL (Fin 3) (ZMod 2))
      (ℙ (ZMod 2) (Fin 3 → ZMod 2))))
    exact DFunLike.congr_fun this g
  · rw [card]; decide
  · have d : Matrix.det (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ≠ 0 := by decide
    refine ⟨GeneralLinearGroup.mkOfDetNeZero _ d, rfl, ?_⟩
    have a0 : (![0,1] : Fin 2 → ZMod 2) ≠ 0 := by decide
    have b0 : (![1,1] : Fin 2 → ZMod 2) ≠ 0 := by decide
    have c0 : (![1,0] : Fin 2 → ZMod 2) ≠ 0 := by decide
    have ab : mk (ZMod 2) _ a0 ≠ mk (ZMod 2) _ b0 := by
      rw [Ne, pt_two]; decide
    have e : (MulAction.toPerm (GeneralLinearGroup.mkOfDetNeZero _ d) :
        Equiv.Perm (ℙ (ZMod 2) (Fin 2 → ZMod 2)))
        = Equiv.swap (mk (ZMod 2) _ a0) (mk (ZMod 2) _ b0) := by
      refine Equiv.ext fun p => ?_
      induction p using Projectivization.ind with
      | h v hv =>
        have all : ∀ v : Fin 2 → ZMod 2, v ≠ 0 → v = ![0,1] ∨ v = ![1,1] ∨ v = ![1,0] := by decide
        have img : ∀ (u u' : Fin 2 → ZMod 2) (hu : u ≠ 0) (hu' : u' ≠ 0),
            !![1,1;0,1] *ᵥ u = u' →
            (MulAction.toPerm (GeneralLinearGroup.mkOfDetNeZero _ d) :
              Equiv.Perm (ℙ (ZMod 2) (Fin 2 → ZMod 2))) (mk _ u hu) = mk _ u' hu' := by
          intro u u' hu hu' h
          change (GeneralLinearGroup.mkOfDetNeZero _ d) • (mk _ u hu : ℙ (ZMod 2) (Fin 2 → ZMod 2)) = _
          rw [act_mk _ _ hu (mulVec_ne _ hu), pt_two]
          exact h
        rcases all v hv with rfl | rfl | rfl
        · rw [img _ _ hv b0 (by decide), Equiv.swap_apply_left]
        · rw [img _ _ hv a0 (by decide), Equiv.swap_apply_right]
        · rw [img _ _ hv c0 (by decide), Equiv.swap_apply_of_ne_of_ne]
          · rw [Ne, pt_two]; decide
          · rw [Ne, pt_two]; decide
    rw [e]
    exact ⟨⟨_, _, ab, rfl⟩, Equiv.Perm.sign_swap ab⟩
  · rw [card]; decide
  · let φ : GL (Fin 3) (ZMod 3) →* ℤˣ := Equiv.Perm.sign.comp
      (MulAction.toPermHom (GL (Fin 3) (ZMod 3)) (ℙ (ZMod 3) (Fin 3 → ZMod 3)))
    change φ g = 1
    have hd : φ (dg 2) = 1 := by
      refine (dg_sign 2 4 (by norm_num)).2.trans ?_
      decide
    have sl : ∀ h : GL (Fin 3) (ZMod 3), h.val.det = 1 → φ h = 1 := by
      intro h hh
      have : h ∈ commutator (GL (Fin 3) (ZMod 3)) := by
        rw [(Astra.LinearTransvections1.Perfect.certificate 2 (ZMod 3)).2.1 (.inl (by omega))]
        exact ⟨⟨h.val, hh⟩, Units.ext rfl⟩
      exact Group.Abelianization.commutator_le_ker φ this
    have dd : (dg 2).val.det = -1 := by
      change (Matrix.diagonal (dvec 2)).det = -1
      rw [Matrix.det_diagonal, Fin.prod_univ_castSucc]
      simp [dvec]
      exact Fin.snoc_last (α := fun _ => ZMod 3) _ _
    have gd : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
    rcases z3 _ gd with h | h
    · exact sl g h
    · have : φ (g * dg 2) = 1 := sl _ (by
        rw [Units.val_mul, Matrix.det_mul, h, dd]; ring)
      rwa [map_mul, hd, mul_one] at this
  · rw [card]; decide
  · refine ⟨dg 3, ?_, ?_⟩
    · change Matrix.diagonal (dvec 3) = _
      congr 1
      funext i; fin_cases i <;> decide
    · obtain ⟨c, sg⟩ := dg_sign 3 13 (by norm_num)
      exact ⟨c, sg.trans (by decide)⟩

end Ten

/-! ### Exercise 11 -/

/-- x.grp.linear.projective-space.11.solution -/
theorem s11 (F : Type*) [Field F] (n : ℕ) (hn : 3 ≤ n) :
    (∀ (v w : Fin n → F) (hv : v ≠ 0) (hw : w ≠ 0), mk F v hv ≠ mk F w hw →
      LinearIndependent F ![v, w]) ∧
    (∃ v : Fin 3 → Fin n → F, ∃ hv : ∀ i, v i ≠ 0,
      Function.Injective (fun i => mk F (v i) (hv i)) ∧
      LinearIndependent F ![v 0, v 1] ∧ LinearIndependent F ![v 0, v 2] ∧
      LinearIndependent F ![v 1, v 2] ∧ ¬ LinearIndependent F v) ∧
    (∀ v u : Fin 3 → Fin n → F, ∀ hv : LinearIndependent F v, ∀ hu : LinearIndependent F u,
      ∃ A : GL (Fin n) F, (∀ i, A.val *ᵥ v i = u i) ∧
        ∀ i, A • (mk F (v i) (hv.ne_zero i) : ℙ F (Fin n → F)) = mk F (u i) (hu.ne_zero i)) ∧
    (¬ IsMultiplyPretransitive PGL(Fin n,F) (ℙ F (Fin n → F)) 3) ∧
    (∃ x y : Fin 3 ↪ ℙ F (Fin n → F), Triples.collinear x ∧ ¬ Triples.collinear y ∧
      ∀ g : PGL(Fin n,F), g • x ≠ y) ∧
    (∀ x y : Fin 3 ↪ ℙ F (Fin n → F), Triples.collinear x → ¬ Triples.collinear y →
      ∀ g : PGL(Fin n,F), g • x ≠ y) := by
  have T := (Triples.certificate (F := F) hn)
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, _, _, _, two⟩ := T
  refine ⟨fun v w hv hw h => indep_of_ne hv hw h, ?_, ?_, two.2.2,
    ⟨x, y, hx, hy, fun g h => hy (((two.1 x y).mp ⟨g, h⟩).mp hx)⟩,
    fun x y hx hy g h => hy (((two.1 x y).mp ⟨g, h⟩).mp hx)⟩
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have ab : a ≠ b := by simp [a, b, Fin.ext_iff]
    let e : Fin n → F := Pi.single a 1
    let f : Fin n → F := Pi.single b 1
    have li : ∀ r s : F, r • e + s • f = 0 → r = 0 ∧ s = 0 := by
      intro r s h
      have h1 := congrFun h a
      have h2 := congrFun h b
      simp [e, f, ab, ab.symm] at h1 h2
      exact ⟨h1, h2⟩
    have p1 : LinearIndependent F ![e, f] := LinearIndependent.pair_iff.mpr li
    have p2 : LinearIndependent F ![e, e+f] := by
      refine LinearIndependent.pair_iff.mpr fun r s h => ?_
      obtain ⟨h1, h2⟩ := li (r+s) s (by rw [← h]; module)
      subst h2
      simpa using h1
    have p3 : LinearIndependent F ![f, e+f] := by
      refine LinearIndependent.pair_iff.mpr fun r s h => ?_
      obtain ⟨h1, h2⟩ := li s (r+s) (by rw [← h]; module)
      subst h1
      simpa using h2
    have nz : ∀ i, ![e, f, e+f] i ≠ 0 := by
      intro i
      fin_cases i
      · exact p1.ne_zero 0
      · exact p1.ne_zero 1
      · exact p2.ne_zero 1
    have dist : ∀ (u w : Fin n → F) (hu : u ≠ 0) (hw : w ≠ 0), LinearIndependent F ![u, w] →
        mk F u hu ≠ mk F w hw := by
      intro u w hu hw h c
      rw [mk_eq_mk_iff'] at c
      obtain ⟨r, hr⟩ := c
      have := LinearIndependent.pair_iff.mp h (-1) r (by rw [hr]; module)
      exact one_ne_zero (neg_eq_zero.mp this.1)
    refine ⟨![e, f, e+f], nz, ?_, p1, p2, p3, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact (dist _ _ _ _ p1 h).elim
        | exact (dist _ _ _ _ p2 h).elim
        | exact (dist _ _ _ _ p3 h).elim
        | exact (dist _ _ _ _ p1 h.symm).elim
        | exact (dist _ _ _ _ p2 h.symm).elim
        | exact (dist _ _ _ _ p3 h.symm).elim
    · intro h
      have := Fintype.linearIndependent_iff.mp h ![1, 1, -1] (by
        simp [Fin.sum_univ_three]
        abel)
      exact one_ne_zero (this 0)
  · intro v u hv hu
    obtain ⟨t, ht⟩ := Extend.matchLists hv hu
    obtain ⟨g, hg⟩ := exists_gl t
    have h : ∀ i, g.val *ᵥ v i = u i := fun i => (hg _).trans (ht i)
    refine ⟨g, h, fun i => ?_⟩
    rw [act_mk g _ (hv.ne_zero i) (mulVec_ne g (hv.ne_zero i)), mk_eq_mk_iff']
    exact ⟨1, by rw [one_smul, h]⟩

/-! ### Exercise 12 -/

section Twelve

set_option synthInstance.maxSize 2000 in
lemma seven : ∀ a b c : V3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c → c ≠ a + b →
    ∀ d : V3, d ≠ 0 →
      d = a ∨ d = b ∨ d = c ∨ d = a+b ∨ d = a+c ∨ d = b+c ∨ d = a+b+c := by decide +kernel

set_option synthInstance.maxSize 2000 in
lemma arith : ∀ a b c : V3, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c → c ≠ a + b →
    a ≠ b + c ∧ a + b + c ≠ 0 ∧ a + b + c = a + (b + c) := by decide +kernel

lemma triples168 : Fintype.card {t : Plane.P × Plane.P × Plane.P //
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2.val ≠ t.1.val + t.2.1.val} = 168 := by
  decide +kernel

lemma triples210 : Fintype.card {t : Plane.P × Plane.P × Plane.P //
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} = 210 := by decide +kernel

def p1 : Plane.P := ⟨![1,0,0], by decide⟩
def p2 : Plane.P := ⟨![0,1,0], by decide⟩
def p3 : Plane.P := ⟨![0,0,1], by decide⟩

/-- x.grp.linear.projective-space.12.solution -/
theorem s12 :
    (∀ ρ ∈ Shared.col, ∀ a b c : Plane.P, a ≠ b → a ≠ c → b ≠ c → c.val ≠ a.val + b.val →
      ρ a = a → ρ b = b → ρ c = c →
      ((∀ d : Plane.P, d.val = a.val + b.val → ρ d = d) ∧
       (∀ d : Plane.P, d.val = a.val + c.val → ρ d = d) ∧
       (∀ d : Plane.P, d.val = b.val + c.val → ρ d = d)) ∧
      (a.val ≠ b.val + c.val ∧
        (∀ s t : Plane.P, s.val = b.val + c.val → t.val = a.val + b.val + c.val →
          Plane.Line {a, s, t} ∧ ρ t = t)) ∧
      ((∀ d : Plane.P, d.val = a.val ∨ d.val = b.val ∨ d.val = c.val ∨ d.val = a.val + b.val ∨
          d.val = a.val + c.val ∨ d.val = b.val + c.val ∨ d.val = a.val + b.val + c.val) ∧ ρ = 1)) ∧
    (∀ σ ∈ Shared.col, ∀ τ ∈ Shared.col, σ p1 = τ p1 → σ p2 = τ p2 → σ p3 = τ p3 → σ = τ) ∧
    (Nat.card {t : Plane.P × Plane.P × Plane.P // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        t.2.2.val ≠ t.1.val + t.2.1.val} = 168 ∧ Nat.card Shared.col ≤ 168) ∧
    (Nat.card (GL (Fin 3) (ZMod 2)) = 168 ∧ Function.Injective Shared.action ∧
      Function.Surjective Shared.action) ∧
    (Nat.card {t : Plane.P × Plane.P × Plane.P //
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} = 210 ∧
      Nat.card Shared.col ≤ 210 ∧ 168 < 210) := by
  have main : ∀ ρ ∈ Shared.col, ∀ a b c : Plane.P, a ≠ b → a ≠ c → b ≠ c → c.val ≠ a.val + b.val →
      ρ a = a → ρ b = b → ρ c = c →
      ((∀ d : Plane.P, d.val = a.val + b.val → ρ d = d) ∧
       (∀ d : Plane.P, d.val = a.val + c.val → ρ d = d) ∧
       (∀ d : Plane.P, d.val = b.val + c.val → ρ d = d)) ∧
      (a.val ≠ b.val + c.val ∧
        (∀ s t : Plane.P, s.val = b.val + c.val → t.val = a.val + b.val + c.val →
          Plane.Line {a, s, t} ∧ ρ t = t)) ∧
      ((∀ d : Plane.P, d.val = a.val ∨ d.val = b.val ∨ d.val = c.val ∨ d.val = a.val + b.val ∨
          d.val = a.val + c.val ∨ d.val = b.val + c.val ∨ d.val = a.val + b.val + c.val) ∧
        ρ = 1) := by
    intro ρ hρ a b c ab ac bc off ha hb hc
    have vab : a.val ≠ b.val := fun h => ab (Subtype.ext h)
    have vac : a.val ≠ c.val := fun h => ac (Subtype.ext h)
    have vbc : b.val ≠ c.val := fun h => bc (Subtype.ext h)
    have third : ∀ x y d : Plane.P, x ≠ y → d.val = x.val + y.val → ρ x = x → ρ y = y →
        ρ d = d := by
      intro x y d xy hd hx hy
      have l := Shared.mem_col.mp hρ _ (show Plane.Line {x, y, d} from ⟨x, y, d, xy, hd, rfl⟩)
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, hx, hy] at l
      exact Subtype.ext ((Plane.third xy l).trans hd.symm)
    have F1 : ∀ d : Plane.P, d.val = a.val + b.val → ρ d = d := fun d h => third a b d ab h ha hb
    have F2 : ∀ d : Plane.P, d.val = a.val + c.val → ρ d = d := fun d h => third a c d ac h ha hc
    have F3 : ∀ d : Plane.P, d.val = b.val + c.val → ρ d = d := fun d h => third b c d bc h hb hc
    obtain ⟨n1, n2, assoc⟩ := arith _ _ _ a.property b.property c.property vab vac vbc off
    have B : ∀ s t : Plane.P, s.val = b.val + c.val → t.val = a.val + b.val + c.val →
        Plane.Line {a, s, t} ∧ ρ t = t := by
      intro s t hs ht
      have as' : a ≠ s := fun h => n1 ((congrArg Subtype.val h).trans hs)
      have ht' : t.val = a.val + s.val := by rw [ht, hs, assoc]
      exact ⟨⟨a, s, t, as', ht', rfl⟩, third a s t as' ht' ha (F3 s hs)⟩
    have all := fun d : Plane.P =>
      seven _ _ _ a.property b.property c.property vab vac vbc off d.val d.property
    refine ⟨⟨F1, F2, F3⟩, ⟨n1, B⟩, all, ?_⟩
    refine Equiv.ext fun d => ?_
    change ρ d = d
    rcases all d with h | h | h | h | h | h | h
    · rw [Subtype.ext h, ha]
    · rw [Subtype.ext h, hb]
    · rw [Subtype.ext h, hc]
    · exact F1 d h
    · exact F2 d h
    · exact F3 d h
    · have s0 : b.val + c.val ≠ 0 := by
        intro h0
        apply vbc
        have : ∀ x y : V3, x + y = 0 → x = y := by decide +kernel
        exact this _ _ h0
      exact (B ⟨_, s0⟩ d rfl h).2
  have A : ∀ σ ∈ Shared.col, ∀ τ ∈ Shared.col, σ p1 = τ p1 → σ p2 = τ p2 → σ p3 = τ p3 → σ = τ := by
    intro σ hσ τ hτ h1 h2 h3
    have hρ : τ⁻¹ * σ ∈ Shared.col := mul_mem (inv_mem hτ) hσ
    have fix : ∀ x, σ x = τ x → (τ⁻¹ * σ) x = x := by
      intro x h
      change τ.symm (σ x) = x
      rw [h, Equiv.symm_apply_apply]
    have := (main _ hρ p1 p2 p3
      (fun h => absurd (congrArg Subtype.val h) (by decide))
      (fun h => absurd (congrArg Subtype.val h) (by decide))
      (fun h => absurd (congrArg Subtype.val h) (by decide))
      (by change (![0,0,1] : V3) ≠ ![1,0,0] + ![0,1,0]; decide)
      (fix _ h1) (fix _ h2) (fix _ h3)).2.2.2
    exact (inv_mul_eq_one.mp this).symm
  have C := Triangles.certificate.2
  refine ⟨main, A, ⟨?_, Triangles.bound⟩, ⟨Shared.order, C.2.1.1, C.2.1.2⟩, ?_,
    Triangles.bound.trans (by omega), by omega⟩
  · rw [Nat.card_eq_fintype_card]; exact triples168
  · rw [Nat.card_eq_fintype_card]; exact triples210

end Twelve

end Arche.Lessons.Sol.L4.B34
