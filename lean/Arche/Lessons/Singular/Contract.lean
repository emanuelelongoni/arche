import Mathlib
import Arche.Lessons.Singular.Local

/-! The dual pieces `z_σ` and the map `Θ` (top.cohomology.duality-all-dimensions.proof, Step 2).
The coefficient of an oriented simplex `[v₀,…,v_n]` in a chain is obtained by contracting the chain
with `v₀`, then with `v₁`, and so on. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Contract
open Pairs Theta Arche.Lessons.Singular.Simplicial Arche.Lessons.Singular.Barycentric
open Arche.Lessons.Singular.Link Arche.Lessons.Singular.Local Function
open Arche.Lessons.Simplicial.Chains (Complex simplex E d word vtx basis canonical d_join d_one
  d_mem join_mem IsMap ordered ordered_set oriented word_zero)
variable {R : Type} [CommRing R] {V : Type} [Fintype V] [LinearOrder V]
local notation "SC" => Arche.Lessons.Simplicial.Chains.C

/-! ### Contractions -/
variable (R) in
/-- The coordinate of the vertex `v`. -/
def co (v : V) : (V →₀ R) →ₗ[R] R := Finsupp.linearCombination R fun w => if w = v then 1 else 0
lemma co_single (v w : V) : co R v (Finsupp.single w 1) = if w = v then 1 else 0 := by simp [co]

variable (R) in
/-- The contraction with the vertex `v`. -/
def ct (v : V) : E R V →ₗ[R] E R V :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (V →₀ R))) (co R v)

lemma ct_vtx (v w : V) (x : E R V) :
    ct R v (vtx R w * x) = (if w = v then (1:R) else 0) • x - vtx R w * ct R v x := by
  have := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm R (V →₀ R)))
    (d := co R v) (Finsupp.single w 1) x
  rw [co_single] at this
  exact this
lemma ct_one (v : V) : ct R v 1 = 0 := by simp [ct]
lemma ct_sq (v : V) (x : E R V) : ct R v (ct R v x) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft _ x
lemma ct_comm (v w : V) (x : E R V) : ct R v (ct R w x) = - ct R w (ct R v x) :=
  CliffordAlgebra.contractLeft_comm _ _ x
lemma ct_d (v : V) (x : E R V) : d R (ct R v x) = - ct R v (d R x) :=
  CliffordAlgebra.contractLeft_comm _ _ x
/-- The boundary is the sum of the contractions with all vertices. -/
lemma d_sum (x : E R V) : d R x = ∑ v, ct R v x := by
  have : (Finsupp.linearCombination R fun _ : V => (1:R)) = ∑ v, co R v := by
    ext v; simp [co_single]
  simp only [d,ct,this,map_sum,LinearMap.sum_apply]

lemma ct_word {v : V} {l : List V} (h : v ∉ l) : ct R v (word R l) = 0 := by
  induction l with
  | nil => simp [word,ct_one]
  | cons a l ih =>
    rw [List.mem_cons,not_or] at h
    rw [word,ct_vtx,ih h.2,ite_eq_right (Ne.symm h.1)]; simp
lemma ct_out {v : V} {s : Finset V} (h : v ∉ s) : ct R v (basis R s) = 0 := by
  rw [canonical]; exact ct_word fun g => h (by rwa [← List.mem_toFinset,ordered_set] at g)
lemma basis_one (v : V) : basis R {v} = vtx R v := by
  rw [basis_list (k := 1) rfl]
  simp [word]

lemma vtx_comm (w : V) (l : List V) :
    word R l * vtx R w = (-1:R)^l.length • (vtx R w * word R l) := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    have : vtx R a * vtx R w = -(vtx R w * vtx R a) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [word,mul_assoc,ih,Algebra.mul_smul_comm,← mul_assoc,this,List.length_cons,pow_succ]
    simp [mul_assoc]

/-- The sign of a simplex against the one with the vertex `w` moved to the end. -/
lemma kap_ex {t : Finset V} {w : V} (h : w ∈ t) : ∃ κ : R, κ * κ = 1 ∧
    basis R (t.erase w) * vtx R w = κ • basis R t := by
  obtain ⟨ε,a,b⟩ := basis_mul (R := R) (s := t.erase w) (t := {w}) (by simp)
  rw [basis_one,Finset.union_comm,← Finset.insert_eq,Finset.insert_erase h] at b
  exact ⟨ε,a,b⟩
variable (R) in
def kap (t : Finset V) (w : V) : R := if h : w ∈ t then (kap_ex (R := R) h).choose else 0
lemma kap_spec {t : Finset V} {w : V} (h : w ∈ t) : kap R t w * kap R t w = 1 ∧
    basis R (t.erase w) * vtx R w = kap R t w • basis R t := by
  rw [kap,dite_eq_left h]; exact (kap_ex (R := R) h).choose_spec

lemma ct_in {t : Finset V} {w : V} (h : w ∈ t) :
    ct R w (basis R t) = ((-1:R)^(t.card+1) * kap R t w) • basis R (t.erase w) := by
  obtain ⟨a,b⟩ := kap_spec (R := R) h
  have c : basis R t = kap R t w • (basis R (t.erase w) * vtx R w) := by rw [b,smul_smul,a,one_smul]
  have e := vtx_comm (R := R) w (ordered (t.erase w))
  rw [← canonical,ordered_length] at e
  have g : t.card + 1 = (t.erase w).card + 2 := by
    rw [Finset.card_erase_of_mem h]; have := Finset.card_pos.mpr ⟨w,h⟩; omega
  rw [c,e,map_smul,map_smul,ct_vtx,ct_out (Finset.notMem_erase w t),ite_eq_left rfl,one_smul,
    mul_zero,sub_zero,smul_smul,g,pow_add,mul_comm]
  simp

variable (R V) in
/-- The boundary with the sign `(-1)^(p+1)` on the simplices with `p + 2` vertices. -/
def dt : E R V →ₗ[R] E R V := (basis R).constr R fun t => (-1:R)^(t.card+1) • d R (basis R t)
lemma dt_basis (t : Finset V) : dt R V (basis R t) = (-1:R)^(t.card+1) • d R (basis R t) := by
  rw [dt,Module.Basis.constr_basis]
/-- The boundary, term by term. -/
lemma dt_sum (t : Finset V) : dt R V (basis R t) = ∑ w ∈ t, kap R t w • basis R (t.erase w) := by
  rw [dt_basis,d_sum,← Finset.sum_subset (Finset.subset_univ t) (fun w _ h => ct_out h),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [ct_in hw,smul_smul,← mul_assoc,← mul_pow]; simp
lemma dt_dt (x : E R V) : dt R V (dt R V x) = 0 := by
  refine LinearMap.congr_fun (f := dt R V ∘ₗ dt R V) (g := 0) ((basis R).ext fun t => ?_) x
  change dt R V (dt R V (basis R t)) = 0
  rcases h : t.card with _|j
  · rw [dt_basis,d_empty h,smul_zero,map_zero]
  · have : dt R V (d R (basis R t)) = ((-1:R)^(j+1) • d R) (d R (basis R t)) :=
      sc_eq (f := dt R V) (g := (-1:R)^(j+1) • d R) (fun u _ hu => by
        rw [dt_basis,hu]; rfl) _ (d_basis h)
    rw [dt_basis,map_smul,this,LinearMap.smul_apply,ddE,smul_zero,smul_zero]

/-! ### Contraction with a chain -/
variable (R V) in
def ev : (V →₀ R) →ₗ[R] Module.End R (E R V) :=
  (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (V →₀ R)))) ∘ₗ
    Finsupp.linearCombination R fun v => co R v
variable (R V) in
/-- Contraction with the vertices of a simplex, the first vertex first. -/
def cE : E R V →ₐ[R] (Module.End R (E R V))ᵐᵒᵖ :=
  ExteriorAlgebra.lift R ⟨(MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ ev R V,fun v => by
    change MulOpposite.op (ev R V v) * MulOpposite.op (ev R V v) = 0
    rw [← MulOpposite.op_mul,MulOpposite.op_eq_zero_iff]
    exact LinearMap.ext fun x => CliffordAlgebra.contractLeft_contractLeft _ x⟩
/-- The contraction of `c` with `y`. -/
def cs (c : E R V) : E R V →ₗ[R] E R V :=
  LinearMap.applyₗ c ∘ₗ (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ (cE R V).toLinearMap
lemma cs_mul (c x y : E R V) : cs c (x * y) = cs (cs c x) y := by
  change (cE R V (x*y)).unop c = (cE R V y).unop ((cE R V x).unop c)
  rw [map_mul]; rfl
lemma cs_vtx (c : E R V) (v : V) : cs c (vtx R v) = ct R v c := by
  change (cE R V (ExteriorAlgebra.ι R _)).unop c = _
  rw [cE,ExteriorAlgebra.lift_ι_apply]
  change ev R V _ c = _
  simp [ev,ct]
lemma cs_one (c : E R V) : cs c 1 = c := by
  change (cE R V 1).unop c = c
  rw [map_one]; rfl

lemma cs_cycle {c : E R V} (h : d R c = 0) (l : List V) : d R (cs c (word R l)) = 0 := by
  induction l generalizing c with
  | nil => rwa [word,cs_one]
  | cons a l ih => rw [word,cs_mul,cs_vtx]; exact ih (by rw [ct_d,h,map_zero,neg_zero])

/-- Contraction with `s` of a chain of `K` is a chain of the link of `s`. -/
lemma cs_link {K : Complex V} {c : E R V} {m : ℕ} {s : Finset V} (hs : s ∈ K.faces)
    (hc : c ∈ SC R K (m+s.card)) : cs c (basis R s) ∈ SC R (lk K s) m := by
  have : ∀ l : List V, l.Nodup → ∀ (S : Finset V) (c : E R V), S ∈ K.faces → (∀ v ∈ l, v ∉ S) →
      c ∈ SC R (lk K S) (m+l.length) → (S ∪ l.toFinset ∈ K.faces →
        cs c (word R l) ∈ SC R (lk K (S ∪ l.toFinset)) m) := by
    intro l
    induction l with
    | nil => intro _ S c _ _ hc _; rw [word,cs_one]; simpa using hc
    | cons a l ih =>
      intro hn S c hS hd hc hK
      rw [List.nodup_cons] at hn
      have e : S ∪ (a :: l).toFinset = insert a S ∪ l.toFinset := by ext; simp
      rw [e] at hK ⊢
      have hS' : insert a S ∈ K.faces := K.down hK Finset.subset_union_left
      rw [word,cs_mul,cs_vtx]
      refine ih hn.2 _ _ hS' (fun v hv g => ?_) ?_ hK
      · rcases Finset.mem_insert.mp g with rfl|g
        · exact hn.1 hv
        · exact hd v (.tail _ hv) g
      · refine sc_into (f := ct R a) (fun t ht hk => ?_) c hc
        by_cases h : a ∈ t
        · rw [ct_in h]
          obtain ⟨p,q⟩ := (lk_iff hS t).mp ht
          refine Submodule.smul_mem _ _ (basis_sc ((lk_iff hS' _).mpr ⟨?_,?_⟩) ?_)
          · refine Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase a t,
              Finset.disjoint_of_subset_right (Finset.erase_subset a t) p⟩
          · convert q using 1
            ext v; simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_erase]
            by_cases g : v = a
            · simp [g,h]
            · simp [g]
          · rw [Finset.card_erase_of_mem h,hk,List.length_cons]; omega
        · rw [ct_out h]; exact Submodule.zero_mem _
  have h := this (ordered s) (ordered_nodup s) ∅ c K.empty (by simp) (by
    rw [ordered_length]
    exact monoC' (fun t ht => (lk_iff K.empty t).mpr ⟨by simp,by simpa using ht⟩) hc)
  rw [ordered_set,Finset.empty_union,← canonical] at h
  exact h hs
where monoC' {K L : Complex V} {k} (h : K.faces ⊆ L.faces) {x : E R V} (hx : x ∈ SC R K k) :
    x ∈ SC R L k := Arche.Lessons.Simplicial.Boundary.monoC h hx

lemma cs_sub : ∀ (l : List V) (t : Finset V), ¬ l.toFinset ⊆ t → cs (basis R t) (word R l) = 0 := by
  intro l
  induction l with
  | nil => intro t h; simp at h
  | cons a l ih =>
    intro t h
    rw [word,cs_mul,cs_vtx]
    by_cases g : a ∈ t
    · rw [ct_in g]
      have : cs (((-1:R)^(t.card+1) * kap R t a) • basis R (t.erase a)) (word R l) =
          ((-1:R)^(t.card+1) * kap R t a) • cs (basis R (t.erase a)) (word R l) := by
        simp [cs]
      rw [this,ih,smul_zero]
      intro q
      apply h
      rw [List.toFinset_cons]
      exact Finset.insert_subset g (q.trans (Finset.erase_subset _ _))
    · rw [ct_out g]; simp [cs]
/-- Contraction as a linear map in the chain. -/
lemma cs_lin (y : E R V) : ∃ f : E R V →ₗ[R] E R V, ∀ c, cs c y = f c :=
  ⟨(cE R V y).unop,fun _ => rfl⟩
lemma cs_smul (r : R) (c y : E R V) : cs (r • c) y = r • cs c y := by
  obtain ⟨f,h⟩ := cs_lin y; rw [h,h,map_smul]
lemma cs_self {l : List V} (h : l.Nodup) : cs (word R l) (word R l) = 1 := by
  induction l with
  | nil => rw [word,cs_one]
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [word,cs_mul,cs_vtx,ct_vtx,ct_word h.1,ite_eq_left rfl,one_smul,mul_zero,sub_zero,ih h.2]

/-- A set of vertices that is not a simplex has the coefficient `0`. -/
lemma cs_off {K : Complex V} {c : E R V} {m : ℕ} {s : Finset V} (hs : s ∉ K.faces)
    (hc : c ∈ SC R K m) : cs c (basis R s) = 0 := by
  let f : E R V →ₗ[R] E R V := (cE R V (basis R s)).unop
  refine sc_eq (f := f) (g := 0) (fun t ht _ => ?_) c hc
  change cs (basis R t) (basis R s) = 0
  rw [canonical R s]
  exact cs_sub _ t (by rw [ordered_set]; exact fun q => hs (K.down ht q))
end Arche.Lessons.Singular.Contract
