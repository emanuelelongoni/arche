import Mathlib
import Arche.Lessons.Singular.Fundamental

/-! The formula `(λ^* b)(Θ(a)) = (a ∪ b)[K]`
(top.cohomology.duality-all-dimensions.proof, Step 5). -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.Singular.Cup
open Pairs Theta Arche.Lessons.Singular.Simplicial Arche.Lessons.Singular.Barycentric
open Arche.Lessons.Singular.Link Arche.Lessons.Singular.Contract
open Arche.Lessons.Singular.Dual Function
open Arche.Lessons.Simplicial.Chains (Complex simplex E d word vtx basis canonical d_join d_one
  d_mem join_mem IsMap ordered ordered_set oriented word_zero push)
open Arche.Lessons.Simplicial.Boundary (onWord)
variable {R : Type} [CommRing R] {V : Type} [Fintype V] [LinearOrder V]
local notation "SC" => Arche.Lessons.Simplicial.Chains.C

variable (R) in
/-- Keep the simplices with all vertices behind `v`. -/
def after (v : V) : E R V →ₐ[R] E R V :=
  ExteriorAlgebra.map (Finsupp.linearCombination R fun w => if v < w then Finsupp.single w 1 else 0)
lemma after_vtx (v w : V) : after R v (vtx R w) = if v < w then vtx R w else 0 := by
  rw [after,vtx,ExteriorAlgebra.map_apply_ι,Finsupp.linearCombination_single,one_smul]
  split_ifs
  · rfl
  · rw [map_zero]
lemma after_all {v : V} {l : List V} (h : ∀ w ∈ l, v < w) : after R v (word R l) = word R l := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    rw [word,map_mul,after_vtx,ite_eq_left (h a (.head _)),ih fun w hw => h w (.tail _ hw)]
lemma after_not {v w : V} {l : List V} (h : w ∈ l) (g : ¬ v < w) : after R v (word R l) = 0 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [word,map_mul]
    rcases List.mem_cons.mp h with rfl|h
    · rw [after_vtx,ite_eq_right g,zero_mul]
    · rw [ih h,mul_zero]
lemma mem_ordered {s : Finset V} {v : V} : v ∈ ordered s ↔ v ∈ s := by
  rw [← List.mem_toFinset,ordered_set]
lemma after_basis {v : V} {s : Finset V} (h : ∀ w ∈ s, v < w) :
    after R v (basis R s) = basis R s := by
  rw [canonical]; exact after_all fun w hw => h w (mem_ordered.mp hw)
lemma after_basis_not {v w : V} {s : Finset V} (h : w ∈ s) (g : ¬ v < w) :
    after R v (basis R s) = 0 := by
  rw [canonical]; exact after_not (mem_ordered.mpr h) g

/-- Sort by the first vertex. -/
lemma first (l : V) {m : ℕ} : ∀ x : E R V, x ∈ SC R (simplex Finset.univ) (m+1) →
    ∑ w ∈ Finset.univ.filter (fun w => l < w), vtx R w * after R w (ct R w x) = after R l x := by
  let f : E R V →ₗ[R] E R V := ∑ w ∈ Finset.univ.filter (fun w => l < w),
    LinearMap.mulLeft R (vtx R w) ∘ₗ (after R w).toLinearMap ∘ₗ ct R w
  have hf (x) : f x = ∑ w ∈ Finset.univ.filter (fun w => l < w), vtx R w * after R w (ct R w x) := by
    simp [f]
  have := sc_eq (K := simplex (Finset.univ : Finset V)) (k := m+1) (f := f)
    (g := (after R l).toLinearMap) (fun t _ hk => ?_)
  · intro x hx; rw [← hf]; exact this x hx
  rw [hf]
  change _ = after R l (basis R t)
  have ne : t.Nonempty := Finset.card_pos.mp (by omega)
  let a := t.min' ne
  have ha : a ∈ t := Finset.min'_mem _ _
  have low (w) (hw : w ∈ t.erase a) : a < w :=
    lt_of_le_of_ne (Finset.min'_le _ _ (Finset.mem_of_mem_erase hw)) (Finset.ne_of_mem_erase hw).symm
  have other (w) (hw : w ≠ a) : vtx R w * after R w (ct R w (basis R t)) = 0 := by
    by_cases g : w ∈ t
    · rw [ct_in g,map_smul,after_basis_not (Finset.mem_erase.mpr ⟨hw.symm,ha⟩)
        (not_lt.mpr (Finset.min'_le _ _ g)),smul_zero,mul_zero]
    · rw [ct_out g,map_zero,mul_zero]
  have main : vtx R a * after R a (ct R a (basis R t)) = basis R t := by
    obtain ⟨e₁,e₂⟩ := sgn_spec (R := R) (s := {a}) (t := t) (Finset.singleton_subset_iff.mpr ha)
    rw [basis_one,← Finset.erase_eq] at e₂
    have : basis R t = sgn R {a} t • (vtx R a * basis R (t.erase a)) := by
      rw [e₂,smul_smul,e₁,one_smul]
    rw [this,map_smul,ct_vtx,ct_out (Finset.notMem_erase a t),mul_zero,sub_zero,ite_eq_left rfl,
      one_smul,map_smul,after_basis low,Algebra.mul_smul_comm]
  by_cases h : l < a
  · rw [Finset.sum_eq_single a (fun w _ hw => other w hw) (fun g => absurd (by simpa using h) g),main,
      after_basis fun w hw => h.trans_le (Finset.min'_le _ _ hw)]
  · rw [after_basis_not ha h]
    exact Finset.sum_eq_zero fun w hw => other w fun e => h (e ▸ (Finset.mem_filter.mp hw).2)

section
variable [Nonempty V]
lemma last_max {S : Finset V} {v : V} (h : v ∈ S) (g : ∀ w ∈ S, w ≤ v) : last (mk S) = v :=
  le_antisymm (g _ (last_mem (σ := mk S) ⟨v,h⟩)) (by
    rw [last,dite_eq_left (show (un (mk S)).Nonempty from ⟨v,h⟩)]; exact Finset.le_max' _ _ h)
lemma le_last {S : Finset V} {v : V} (h : v ∈ S) : v ≤ last (mk S) := by
  rw [last,dite_eq_left (show (un (mk S)).Nonempty from ⟨v,h⟩)]; exact Finset.le_max' _ _ h

/-- `λ` sends a dual piece to the simplices that follow the last vertex: the others have two equal
last vertices. -/
lemma push_G (m : ℕ) {S : Finset V} (ne : S.Nonempty) {x : E R V}
    (hx : x ∈ SC R (simplex Finset.univ) m) :
    push R last (G m S x) = vtx R (last (mk S)) * after R (last (mk S)) x := by
  have pv (T : Finset V) : push R last (vtx R (mk T)) = vtx R (last (mk T)) := by
    have := onWord (R := R) last [mk T]
    simpa [word] using this
  induction m generalizing S x with
  | zero =>
    have : x = aug R V x • (1 : E R V) := sc_eq (f := LinearMap.id)
      (g := (aug R V).smulRight (1 : E R V)) (fun t _ hk => by
        rw [Finset.card_eq_zero.mp hk]
        change basis R ∅ = aug R V (basis R ∅) • (1 : E R V)
        rw [basis_empty,aug_one,one_smul]) x hx
    rw [G_zero,map_smul,pv]
    conv_rhs => rw [this,map_smul,map_one,Algebra.mul_smul_comm,mul_one]
  | succ m ih =>
    rw [G_succ,map_mul,pv,map_sum,← first _ x hx,Finset.mul_sum,Finset.mul_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hw : ct R w x ∈ SC R (simplex (Finset.univ : Finset V)) m := by
      refine sc_into (f := ct R w) (fun t _ hk => ?_) x hx
      by_cases g : w ∈ t
      · rw [ct_in g]
        exact Submodule.smul_mem _ _ (basis_sc (Finset.subset_univ _) (by
          rw [Finset.card_erase_of_mem g,hk]; rfl))
      · rw [ct_out g]; exact Submodule.zero_mem _
    rw [ih (Finset.insert_nonempty _ _) hw]
    split_ifs with g
    · rw [last_max (Finset.mem_insert_self w S) fun v hv => ?_]
      rcases Finset.mem_insert.mp hv with rfl|hv
      · exact le_rfl
      · exact (le_last hv).trans g.le
    · rw [last_max (S := insert w S) (v := last (mk S))
        (Finset.mem_insert_of_mem (last_mem (σ := mk S) ne)) fun v hv => ?_]
      · rw [← mul_assoc,show vtx R (last (mk S)) * vtx R (last (mk S)) = 0 from
          ExteriorAlgebra.ι_sq_zero _,zero_mul]
      · rcases Finset.mem_insert.mp hv with rfl|hv
        · exact not_lt.mp g
        · exact le_last hv
end

/-- `(a ∪ b)[v₀,…,v_n] = a[v₀,…,v_p] b[v_p,…,v_n]` for `v₀ < … < v_n`. -/
def cup (p : ℕ) (a b : E R V →ₗ[R] R) : E R V →ₗ[R] R := (basis R).constr R fun u =>
  a (word R ((ordered u).take (p+1))) * b (word R ((ordered u).drop p))

lemma cs_front {l m : List V} (h : (l ++ m).Nodup) : cs (word R (l ++ m)) (word R l) = word R m := by
  induction l with
  | nil => rw [word,cs_one]; rfl
  | cons a l ih =>
    rw [List.cons_append,List.nodup_cons] at h
    rw [List.cons_append,word,word,cs_mul,cs_vtx,ct_vtx,ct_word h.1,ite_eq_left rfl,one_smul,
      mul_zero,sub_zero,ih h.2]

/-- `b(λ_* Θ(a)) = (a ∪ b)(c)`. -/
theorem formula [Nonempty V] {K : Complex V} {n p q : ℕ} (hpq : p + q = n) {c : E R V}
    (hc : c ∈ SC R K (n+1)) (a b : E R V →ₗ[R] R) :
    b (push R last (theta n c q a)) = cup p a b c := by
  choose f hf using fun s : Finset V => cs_lin (R := R) (basis R s)
  have L (c : E R V) : b (push R last (theta n c q a)) =
      (∑ s ∈ Finset.univ.filter (fun s : Finset V => s.card + q = n+1),
        a (basis R s) • (b ∘ₗ (push R last).toLinearMap ∘ₗ G q s ∘ₗ f s)) c := by
    simp [theta_apply,hf,LinearMap.sum_apply]
  rw [L]
  refine sc_eq (fun u _ hu => ?_) c hc
  rw [← L,theta_apply,map_sum,map_sum,cup,Module.Basis.constr_basis]
  -- The simplex `u = [v₀,…,v_n]`, cut at `v_p`.
  obtain ⟨l₁,v,l₂,hl,hp⟩ : ∃ l₁ v l₂, ordered u = l₁ ++ v :: l₂ ∧ l₁.length = p := by
    have : p < (ordered u).length := by rw [ordered_length,hu]; omega
    exact ⟨(ordered u).take p,(ordered u)[p],(ordered u).drop (p+1),by
      rw [← List.drop_eq_getElem_cons this,List.take_append_drop],by simp; omega⟩
  have sorted : (l₁ ++ v :: l₂).Pairwise (· < ·) := by
    rw [← hl]
    exact List.pairwise_ofFn.mpr fun i j h => (u.orderEmbOfFin rfl).strictMono h
  have cut : l₁ ++ v :: l₂ = (l₁ ++ [v]) ++ l₂ := by simp
  have nodup : ((l₁ ++ [v]) ++ l₂).Nodup := cut ▸ hl ▸ ordered_nodup u
  let s₀ := (l₁ ++ [v]).toFinset
  have n₁ : (l₁ ++ [v]).Nodup := (List.nodup_append.mp nodup).1
  have mu (w : V) : w ∈ u ↔ w ∈ s₀ ∨ w ∈ l₂ := by
    rw [← mem_ordered,hl,cut,List.mem_append,← List.mem_toFinset (l := l₁ ++ [v])]
  have hv : v ∈ s₀ := by simp [s₀]
  have le (w) (hw : w ∈ s₀) : w ≤ v := by
    rcases List.mem_append.mp (List.mem_toFinset.mp hw) with h|h
    · exact ((List.pairwise_append.mp sorted).2.2 w h v (.head _)).le
    · exact (List.mem_singleton.mp h).le
  have gt (w) (hw : w ∈ l₂) : v < w :=
    (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 w hw
  have card₀ : s₀.card = p+1 := by rw [List.toFinset_card_of_nodup n₁]; simp [hp]
  have term (s : Finset V) (hs : s.card + q = n+1) :
      b (push R last (a (basis R s) • G q s (cs (basis R u) (basis R s)))) =
        a (basis R s) * b (vtx R (last (mk s)) * after R (last (mk s)) (cs (basis R u) (basis R s))) := by
    have ne : s.Nonempty := Finset.card_pos.mp (by omega)
    have : cs (basis R u) (basis R s) ∈ SC R (simplex (Finset.univ : Finset V)) q :=
      Arche.Lessons.Simplicial.Boundary.monoC (fun _ _ => Finset.subset_univ _)
        (cs_link (K := simplex Finset.univ) (Finset.subset_univ s)
          (basis_sc (Finset.subset_univ u) (by omega)))
    rw [map_smul,map_smul,smul_eq_mul,push_G q ne this]
  rw [Finset.sum_eq_single s₀]
  · rw [term s₀ (by omega),last_max hv le]
    obtain ⟨ε,h₁,h₂⟩ : ∃ ε : R, ε * ε = 1 ∧ basis R s₀ = ε • word R (l₁ ++ [v]) := by
      rcases oriented R n₁ with h|h
      · exact ⟨1,one_mul 1,by rw [h,one_smul]⟩
      · exact ⟨-1,by ring,by rw [h,smul_neg,neg_one_smul,neg_neg]⟩
    rw [h₂,canonical R u,hl]
    have e₁ : (l₁ ++ v :: l₂).take (p+1) = l₁ ++ [v] := by
      rw [cut,← hp]; exact List.take_left' (by simp)
    have e₂ : (l₁ ++ v :: l₂).drop p = v :: l₂ := by rw [← hp]; exact List.drop_left
    rw [e₁,e₂,cut]
    simp only [map_smul,cs_front nodup,after_all gt,Algebra.mul_smul_comm,smul_eq_mul]
    rw [← word]
    linear_combination (a (word R (l₁ ++ [v])) * b (word R (v :: l₂))) * h₁
  · intro s hs hne
    have hs := (Finset.mem_filter.mp hs).2
    rw [term s hs]
    by_cases g : s ⊆ u
    · -- Some vertex of `u` outside `s` comes before the last vertex of `s`.
      obtain ⟨x,hx,hx'⟩ : ∃ x ∈ s, x ∉ s₀ := by
        by_contra h
        push Not at h
        exact hne (Finset.eq_of_subset_of_card_le h (by omega))
      obtain ⟨y,hy,hy'⟩ : ∃ y ∈ s₀, y ∉ s := by
        by_contra h
        push Not at h
        exact hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
      have yx : y < x := (le y hy).trans_lt (gt x (((mu x).mp (g hx)).resolve_left hx'))
      have : after R (last (mk s)) (cs (basis R u) (basis R s)) = 0 := by
        obtain ⟨h₁,h₂⟩ := sgn_spec (R := R) g
        have : basis R u = sgn R s u • word R (ordered s ++ ordered (u \ s)) := by
          rw [word_app,← canonical,← canonical,h₂,smul_smul,h₁,one_smul]
        rw [this,cs_smul,canonical R s,cs_front,map_smul,
          after_not (mem_ordered.mpr (Finset.mem_sdiff.mpr ⟨(mu y).mpr (.inl hy),hy'⟩))
            (not_lt.mpr (yx.le.trans (le_last hx))),smul_zero]
        exact List.Nodup.append (ordered_nodup s) (ordered_nodup _) fun a ha hb =>
          (Finset.mem_sdiff.mp (mem_ordered.mp hb)).2 (mem_ordered.mp ha)
      rw [this,mul_zero,map_zero,mul_zero]
    · have : cs (basis R u) (basis R s) = 0 := by
        rw [canonical R s]; exact cs_sub _ _ (by rwa [ordered_set])
      rw [this,map_zero,mul_zero,map_zero,mul_zero]
  · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s₀,by omega⟩) h
end Arche.Lessons.Singular.Cup
