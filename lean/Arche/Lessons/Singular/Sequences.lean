import Mathlib
import Arche.Lessons.Singular.Pairs

/-! Chases for top.singular.excision.proof that take place in any complex: small chains (Step 4),
the second isomorphism theorem (Step 5) and the sequence of Mayer and Vietoris (Step 5). -/
noncomputable section
namespace Arche.Lessons.Singular.Sequences
open Pairs Function
universe u v w
variable {R : Type v} [CommRing R] {C : Cx.{u} R}

section small
variable (S : ∀ k, C.M k →ₗ[R] C.M k) (T : ∀ k, C.M k →ₗ[R] C.M (k+1))
  (Sd : ∀ k x, C.d k (S (k+1) x) = S k (C.d k x))
  (Td₀ : ∀ x, C.d 0 (T 0 x) = x - S 0 x)
  (Td : ∀ k x, C.d (k+1) (T (k+1) x) + T k (C.d k x) = x - S (k+1) x)

/-- `T_m = T(1 + S + … + S^{m-1})`. -/
def Tm (m k : ℕ) (x : C.M k) : C.M (k+1) := ∑ i ∈ Finset.range m, T k ((S k)^[i] x)

include Sd in
lemma iter_bd (m k) (x : C.M (k+1)) : C.d k ((S (k+1))^[m] x) = (S k)^[m] (C.d k x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply',Sd,ih,iterate_succ_apply']

include Sd Td in
/-- `∂T_m + T_m∂ = 1 - S^m`. -/
lemma Tm_bd (m k) (x : C.M (k+1)) :
    C.d (k+1) (Tm S T m (k+1) x) + Tm S T m k (C.d k x) = x - (S (k+1))^[m] x := by
  rw [Tm,Tm,map_sum,← Finset.sum_add_distrib,
    Finset.sum_congr rfl (g := fun i => (S (k+1))^[i] x - (S (k+1))^[i+1] x) fun i _ => by
      rw [← iter_bd S Sd,Td,iterate_succ_apply'],Finset.sum_range_sub']
  rfl

include Td₀ in
lemma Tm_bd₀ (m) (x : C.M 0) : C.d 0 (Tm S T m 0 x) = x - (S 0)^[m] x := by
  rw [Tm,map_sum,Finset.sum_congr rfl (g := fun i => (S 0)^[i] x - (S 0)^[i+1] x) fun i _ => by
      rw [Td₀,iterate_succ_apply'],Finset.sum_range_sub']
  rfl

variable {P Q : Sub C}

lemma iter_mem (h : ∀ k, ∀ x ∈ P.S k, S k x ∈ P.S k) (m k) (x) (hx : x ∈ P.S k) :
    (S k)^[m] x ∈ P.S k := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [iterate_succ_apply']; exact h _ _ ih

lemma Tm_mem (h : ∀ k, ∀ x ∈ P.S k, S k x ∈ P.S k) (g : ∀ k, ∀ x ∈ P.S k, T k x ∈ P.S (k+1))
    (m k) (x) (hx : x ∈ P.S k) : Tm S T m k x ∈ P.S (k+1) :=
  Submodule.sum_mem _ fun i _ => g _ _ (iter_mem S h i k x hx)

include Sd Td₀ Td in
/-- Step 4. If each chain is moved into `P` by a power of `S`, then `P / Q` and the whole complex
modulo `Q` have the same homology. -/
theorem small (SP : ∀ k, ∀ x ∈ P.S k, S k x ∈ P.S k)
    (SQ : ∀ k, ∀ x ∈ Q.S k, S k x ∈ Q.S k) (TP : ∀ k, ∀ x ∈ P.S k, T k x ∈ P.S (k+1))
    (TQ : ∀ k, ∀ x ∈ Q.S k, T k x ∈ Q.S (k+1)) (ev : ∀ k x, ∃ m, (S k)^[m] x ∈ P.S k) (k : ℕ) :
    Bijective (inc (le_all P) (le_refl Q) k) := by
  -- `z - S^m z` is a boundary, up to `Q`, for each relative cycle `z`.
  have move (m : ℕ) {z : C.M k} {P' : Sub C} (hz : z ∈ Z P' Q k) :
      ∃ q ∈ Q.S k, C.d k (Tm S T m k z) + q = z - (S k)^[m] z := by
    cases k with
    | zero => exact ⟨0,Submodule.zero_mem _,by rw [Tm_bd₀ S T Td₀,add_zero]⟩
    | succ k => exact ⟨_,Tm_mem S T SQ TQ m k _ hz.2,Tm_bd S T Sd Td m k z⟩
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,hz,rfl⟩ := rep x
    obtain ⟨c,_,q,hq,e⟩ := mem_B.mp ((cls_zero _).mp hx)
    have e : C.d k c + q = z := e
    obtain ⟨m,hm⟩ := ev (k+1) c
    obtain ⟨r,hr,f⟩ := move m hz
    refine (cls_zero _).mpr (mem_B.mpr ⟨Tm S T m k z + (S (k+1))^[m] c,
      Submodule.add_mem _ (Tm_mem S T SP TP m k z (Z_le hz)) hm,r + (S k)^[m] q,
      Submodule.add_mem _ hr (iter_mem S SQ m k q hq),?_⟩)
    have : (S k)^[m] z = (S k)^[m] (C.d k c) + (S k)^[m] q := by
      rw [← e]; exact iterate_map_add (S k) m _ _
    rw [map_add,iter_bd S Sd,add_add_add_comm,f,← this,sub_add_cancel]
  · intro y
    obtain ⟨z,hz,rfl⟩ := rep y
    obtain ⟨m,hm⟩ := ev k z
    obtain ⟨q,hq,f⟩ := move m hz
    have cyc : (S k)^[m] z ∈ Z P Q k := by
      cases k with
      | zero => exact hm
      | succ k =>
        refine ⟨hm,?_⟩
        change C.d k _ ∈ Q.S k
        rw [iter_bd S Sd]
        exact iter_mem S SQ m k _ hz.2
    refine ⟨cls cyc,(cls_eq _ _).mpr (mem_B.mpr ⟨-Tm S T m k z,trivial,-q,
      Submodule.neg_mem _ hq,?_⟩)⟩
    change _ = (S k)^[m] z - z
    rw [map_neg,← neg_add,f,neg_sub]
end small

/-- Step 5. `P / (P ∩ A) ≅ (P + A) / A`. -/
theorem second {P A M J : Sub C} (hM : ∀ k, M.S k = P.S k ⊓ A.S k)
    (hJ : ∀ k, J.S k = P.S k ⊔ A.S k) (hP : P ≤ J) (hA : M ≤ A) (k : ℕ) :
    Bijective (inc hP hA k) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z,hz,rfl⟩ := rep x
    obtain ⟨c,hc,a,ha,e⟩ := mem_B.mp ((cls_zero _).mp hx)
    have e : C.d k c + a = z := e
    rw [hJ] at hc
    obtain ⟨p,hp,b,hb,rfl⟩ := Submodule.mem_sup.mp hc
    rw [map_add,add_assoc] at e
    refine (cls_zero _).mpr (mem_B.mpr ⟨p,hp,C.d k b + a,?_,e⟩)
    rw [hM]
    refine ⟨?_,Submodule.add_mem _ (A.cl _ _ hb) ha⟩
    rw [← add_sub_cancel_left (C.d k p) (C.d k b + a),e]
    exact Submodule.sub_mem _ (Z_le hz) (P.cl _ _ hp)
  · intro y
    obtain ⟨z,hz,rfl⟩ := rep y
    have hz' := Z_le hz
    rw [hJ] at hz'
    obtain ⟨p,hp,a,ha,rfl⟩ := Submodule.mem_sup.mp hz'
    have cyc : p ∈ Z P M k := by
      cases k with
      | zero => exact hp
      | succ k =>
        refine ⟨hp,?_⟩
        change C.d k p ∈ M.S k
        rw [hM]
        refine ⟨P.cl _ _ hp,?_⟩
        have := hz.2
        rw [← add_sub_cancel_right p a,map_sub]
        exact Submodule.sub_mem _ this (A.cl _ _ ha)
    refine ⟨cls cyc,(cls_eq _ _).mpr (mem_B.mpr ⟨0,Submodule.zero_mem _,-a,
      Submodule.neg_mem _ ha,?_⟩)⟩
    change _ = p - (p + a)
    rw [map_zero]; abel

/-! ### The sequence of `0 → M → U ⊕ V → J → 0` -/
section mv
variable {U V M J Q : Sub C} (hM : ∀ k, M.S k = U.S k ⊓ V.S k) (hJ : ∀ k, J.S k = U.S k ⊔ V.S k)
  (MU : M ≤ U) (MV : M ≤ V) (UJ : U ≤ J) (VJ : V ≤ J) (hQ : Q ≤ M)

/-- `x ↦ (x,-x)`. -/
def diffs (k : ℕ) : H M Q k →ₗ[R] H U Q k × H V Q k :=
  (inc MU (le_refl Q) k).prod (-inc MV (le_refl Q) k)
/-- `(x,y) ↦ x + y`. -/
def sums (k : ℕ) : H U Q k × H V Q k →ₗ[R] H J Q k :=
  (inc UJ (le_refl Q) k).coprod (inc VJ (le_refl Q) k)

include hM hJ hQ MU MV UJ in
/-- The connecting map: the class of `u + v` goes to the class of `∂u`. -/
lemma connecting (k : ℕ) : ∃ δ : H J Q (k+1) →ₗ[R] H M Q k,
    ∀ (p q : C.M (k+1)) (_ : p ∈ U.S (k+1)) (_ : q ∈ V.S (k+1)) (h : p + q ∈ Z J Q (k+1))
      (g : C.d k p ∈ Z M Q k), δ (cls h) = cls g := by
  let e := LinearEquiv.ofBijective _ (second hM hJ UJ MV (k+1))
  refine ⟨con MU hQ k ∘ₗ e.symm.toLinearMap ∘ₗ inc (le_refl J) (fun k => (hQ k).trans (MV k)) (k+1),
    fun p q hp hq h g => ?_⟩
  have hd : C.d k p ∈ M.S k := Z_le g
  have : e (cls (z := p) ⟨hp,hd⟩) =
      inc (le_refl J) (fun k => (hQ k).trans (MV k)) (k+1) (cls h) := by
    refine (cls_eq _ _).mpr (mem_B.mpr ⟨0,Submodule.zero_mem _,-q,Submodule.neg_mem _ hq,?_⟩)
    change _ = p - (p + q)
    rw [map_zero]; abel
  change con MU hQ k (e.symm (inc _ _ _ (cls h))) = _
  rw [← this,LinearEquiv.symm_apply_apply]
  rfl

include hM hQ in
/-- The boundary of `u` lies in `U ∩ V`, if `∂(u+v)` lies in `Q`. -/
lemma half {k : ℕ} {p q : C.M (k+1)} (hp : p ∈ U.S (k+1)) (hq : q ∈ V.S (k+1))
    (h : p + q ∈ Z J Q (k+1)) : C.d k p ∈ Z M Q k := by
  have a : C.d k p ∈ M.S k := by
    rw [hM]
    refine ⟨U.cl _ _ hp,?_⟩
    rw [← add_sub_cancel_right p q,map_sub]
    exact Submodule.sub_mem _ (((hM k).le.trans inf_le_right) (hQ k h.2)) (V.cl _ _ hq)
  exact dZ (P := U) hp a

include hM hJ hQ in
/-- top.singular.excision.proof, Step 5 (d), for subcomplexes. -/
theorem mayerVietoris : ∃ δ : ∀ k, H J Q (k+1) →ₗ[R] H M Q k,
    (∀ k, Exact (diffs MU MV k : H M Q k →ₗ[R] _) (sums UJ VJ k)) ∧
    (∀ k, Exact (sums UJ VJ (k+1)) (δ k)) ∧
    (∀ k, Exact (δ k) (diffs MU MV k)) ∧ Surjective (sums (Q := Q) UJ VJ 0) := by
  choose δ rule using connecting hM hJ MU MV UJ hQ
  refine ⟨δ,?_,?_,?_,?_⟩
  · intro k
    rintro ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := rep x
      obtain ⟨b,hb,rfl⟩ := rep y
      obtain ⟨c,hc,q,hq,e⟩ := mem_B.mp ((cls_zero (Submodule.add_mem _ ((into_id UJ).Z (into_id
        (le_refl Q)) ha) ((into_id VJ).Z (into_id (le_refl Q)) hb))).mp h)
      have e : C.d k c + q = a + b := e
      rw [hJ] at hc
      obtain ⟨p,hp,r,hr,rfl⟩ := Submodule.mem_sup.mp hc
      rw [map_add] at e
      have e' : a - C.d k p = C.d k r + q - b := by
        rw [sub_eq_iff_eq_add,sub_add_eq_add_sub,eq_sub_iff_add_eq,← e]; abel
      have hm : a - C.d k p ∈ M.S k := by
        rw [hM]
        refine ⟨Submodule.sub_mem _ (Z_le ha) (U.cl _ _ hp),?_⟩
        rw [e']
        exact Submodule.sub_mem _ (Submodule.add_mem _ (V.cl _ _ hr)
          (((hM k).le.trans inf_le_right) (hQ k hq))) (Z_le hb)
      have hz : a - C.d k p ∈ Z M Q k := by
        cases k with
        | zero => exact hm
        | succ k =>
          refine ⟨hm,?_⟩
          change C.d k _ ∈ Q.S k
          rw [map_sub,C.dd,sub_zero]
          exact ha.2
      refine ⟨cls hz,Prod.ext ?_ ?_⟩
      · refine (cls_eq _ _).mpr (mem_B.mpr ⟨-p,Submodule.neg_mem _ hp,0,Submodule.zero_mem _,?_⟩)
        change _ = a - C.d k p - a
        rw [map_neg]; abel
      · change -(inc MV (le_refl Q) k (cls hz)) = _
        rw [neg_eq_iff_add_eq_zero]
        refine (cls_zero (Submodule.add_mem _ ((into_id MV).Z (into_id
          (le_refl Q)) hz) hb)).mpr (mem_B.mpr ⟨r,hr,q,hq,?_⟩)
        change _ = a - C.d k p + b
        rw [e']; abel
    · rintro ⟨m,hm⟩
      obtain ⟨z,hz,rfl⟩ := rep m
      rw [← hm]
      change inc UJ (le_refl Q) k (inc MU (le_refl Q) k (cls hz)) +
        inc VJ (le_refl Q) k (-(inc MV (le_refl Q) k (cls hz))) = 0
      rw [map_neg]
      exact add_neg_cancel _
  · intro k x
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := rep x
      have hz' := Z_le hz
      rw [hJ] at hz'
      obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz'
      have hd := half hM hQ hp hq hz
      rw [rule k p q hp hq hz hd] at h
      obtain ⟨m,hm,r,hr,e⟩ := mem_B.mp ((cls_zero _).mp h)
      have h₁ : p - m ∈ Z U Q (k+1) := by
        refine ⟨Submodule.sub_mem _ hp (MU _ hm),?_⟩
        change C.d k _ ∈ Q.S k
        rw [map_sub,← e,add_sub_cancel_left]; exact hr
      have h₂ : q + m ∈ Z V Q (k+1) := by
        refine ⟨Submodule.add_mem _ hq (MV _ hm),?_⟩
        change C.d k _ ∈ Q.S k
        have : C.d k (q + m) = C.d k (p + q) - r := by
          rw [map_add,map_add,← e]; abel
        rw [this]
        exact Submodule.sub_mem _ hz.2 hr
      refine ⟨(cls h₁,cls h₂),?_⟩
      refine (cls_eq (Submodule.add_mem _ ((into_id UJ).Z (into_id
        (le_refl Q)) h₁) ((into_id VJ).Z (into_id (le_refl Q)) h₂)) hz).mpr
          (mem_B.mpr ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,?_⟩)
      change _ = p - m + (q + m) - (p + q)
      rw [map_zero]; abel
    · rintro ⟨⟨x,y⟩,rfl⟩
      obtain ⟨a,ha,rfl⟩ := rep x
      obtain ⟨b,hb,rfl⟩ := rep y
      have hab : a + b ∈ Z J Q (k+1) := Submodule.add_mem _ ((into_id UJ).Z (into_id
        (le_refl Q)) ha) ((into_id VJ).Z (into_id (le_refl Q)) hb)
      refine (rule k a b ha.1 hb.1 hab (half hM hQ ha.1 hb.1 hab)).trans ?_
      exact (cls_zero _).mpr (mem_B.mpr ⟨0,Submodule.zero_mem _,_,ha.2,by rw [map_zero,zero_add]⟩)
  · intro k x
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := rep x
      obtain ⟨p,hp,q,hq,e⟩ := mem_B.mp ((cls_zero _).mp (congrArg Prod.fst h))
      obtain ⟨r,hr,s,hs,f⟩ := mem_B.mp ((cls_zero _).mp (neg_eq_zero.mp (congrArg Prod.snd h)))
      have e : C.d k p + q = z := e
      have f : C.d k r + s = z := f
      have hw : p + -r ∈ Z J Q (k+1) := by
        refine ⟨Submodule.add_mem _ (UJ _ hp) (Submodule.neg_mem _ (VJ _ hr)),?_⟩
        change C.d k _ ∈ Q.S k
        have : C.d k (p + -r) = s - q := by
          rw [map_add,map_neg,eq_sub_of_add_eq e,eq_sub_of_add_eq f]; abel
        rw [this]
        exact Submodule.sub_mem _ hs hq
      refine ⟨cls hw,?_⟩
      rw [rule k p (-r) hp (Submodule.neg_mem _ hr) hw (half hM hQ hp (Submodule.neg_mem _ hr) hw)]
      refine (cls_eq _ _).mpr (mem_B.mpr ⟨0,Submodule.zero_mem _,-q,Submodule.neg_mem _ hq,?_⟩)
      rw [← e,map_zero]; abel
    · rintro ⟨y,rfl⟩
      obtain ⟨z,hz,rfl⟩ := rep y
      have hz' := Z_le hz
      rw [hJ] at hz'
      obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz'
      rw [rule k p q hp hq hz (half hM hQ hp hq hz)]
      refine Prod.ext ?_ ((neg_eq_zero (a := inc MV (le_refl Q) k
        (cls (half hM hQ hp hq hz)))).mpr ?_)
      · exact (cls_zero _).mpr (mem_B.mpr ⟨p,hp,0,Submodule.zero_mem _,add_zero _⟩)
      · refine (cls_zero _).mpr (mem_B.mpr ⟨-q,Submodule.neg_mem _ hq,_,hz.2,?_⟩)
        change C.d k (-q) + C.d k (p + q) = C.d k p
        rw [map_neg,map_add]; abel
  · intro x
    obtain ⟨z,hz,rfl⟩ := rep x
    have hz' : z ∈ J.S 0 := hz
    rw [hJ] at hz'
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz'
    exact ⟨(cls (z := p) hp,cls (z := q) hq),rfl⟩
end mv
end Arche.Lessons.Singular.Sequences
