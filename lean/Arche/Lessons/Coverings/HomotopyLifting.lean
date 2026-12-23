import Mathlib

namespace Arche.Lessons.Coverings.HomotopyLifting
open Set Filter Topology
open scoped unitInterval
noncomputable section

-- The subdivision and gluing arguments adapt Mathlib/Topology/Homotopy/Lifting
-- (Copyright 2025 Junyan Xu, Apache 2.0) to choose sheets directly on parameter neighbourhoods.
open Function
variable {E X A : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace A]
  {p : E → X} (hp : IsCoveringMap p)
include hp

lemma cylinder (F : C(I × A,X)) (f : C(A,E)) (h : ∀ a, p (f a) = F (0,a)) (a : A) :
    ∃ N, a ∈ N ∧ IsOpen N ∧ ∃ g : I × A → E, ContinuousOn g (univ ×ˢ N) ∧
      EqOn (p ∘ g) F (univ ×ˢ N) ∧ ∀ b, g (0,b) = f b := by
  let U x := (hp x).2.choose
  choose memU op _ H _ using fun x => (hp x).2.choose_spec
  obtain ⟨t,t0,mono,⟨m,hm⟩,sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun x => (op x).preimage (F.continuous.comp (Continuous.prodMk_left a)))
      fun s _ => mem_iUnion.mpr ⟨F (s,a),memU _⟩
  suffices ∀ n, ∃ N, a ∈ N ∧ IsOpen N ∧ ∃ g : I × A → E,
      ContinuousOn g (Icc 0 (t n) ×ˢ N) ∧ EqOn (p ∘ g) F (Icc 0 (t n) ×ˢ N) ∧
      ∀ b, g (0,b) = f b by
    have e : Icc (0:I) (t m) = univ := by
      rw [hm _ le_rfl]
      exact eq_univ_iff_forall.mpr fun _ => ⟨bot_le,le_top⟩
    simpa only [e] using this m
  intro n
  induction n with
  | zero =>
    refine ⟨univ, trivial, isOpen_univ, f ∘ Prod.snd,
      (f.continuous.comp continuous_snd).continuousOn, ?_,fun _ => rfl⟩
    rintro ⟨s,b⟩ ⟨hs,_⟩
    change s ∈ Icc 0 (t 0) at hs
    rw [t0,Icc_self,mem_singleton_iff] at hs
    subst s
    exact h b
  | succ n ih => ?_
  obtain ⟨N,ha,oN,g,cg,pg,g0⟩ := ih
  obtain ⟨x,hx⟩ := sub n
  have tube : Icc (t n) (t (n+1)) ×ˢ {a} ⊆ F ⁻¹' U x := by
    rintro ⟨s,b⟩ ⟨hs,hb⟩
    change b = a at hb
    subst b
    exact hx hs
  obtain ⟨u,v,_,ov,hu,hv,huv⟩ := generalized_tube_lemma isClosed_Icc.isCompact
    isCompact_singleton ((op x).preimage F.continuous) tube
  have tn : t n ∈ Icc 0 (t n) := ⟨bot_le,le_rfl⟩
  have pa : p (g (t n,a)) = F (t n,a) := pg ⟨tn,ha⟩
  have mem : p (g (t n,a)) ∈ U x := pa.symm ▸ hx ⟨le_rfl,mono n.le_succ⟩
  have : Nonempty ↥(p ⁻¹' {x}) := ⟨(H x ⟨g (t n,a),mem⟩).2⟩
  have := (hp x).discreteTopology_fiber
  let q := (hp x).toTrivialization
  let i := (q (g (t n,a))).2
  let V := q.source ∩ (Prod.snd ∘ q) ⁻¹' {i}
  have oV : IsOpen V := q.continuousOn_toFun.isOpen_inter_preimage q.open_source
    (continuous_snd.isOpen_preimage {_} (isOpen_discrete _))
  have c := cg.comp (Continuous.prodMk_right (t n)).continuousOn
    (show MapsTo (fun b => (t n,b)) N (Icc 0 (t n) ×ˢ N) from fun _ hb => ⟨tn,hb⟩)
  refine ⟨_,?_,
    ov.inter (c.isOpen_inter_preimage oN oV),
    fun z => if z.1 ≤ t n then g z else q.invFun (F z,i),
    .if (fun z hz => ?_) (cg.mono fun z hz => ?_) ?_, fun z hz => ?_, fun b => ?_⟩
  · exact ⟨singleton_subset_iff.mp hv,ha,q.mem_source.mpr mem,rfl⟩
  · have ht := mem_ofPred.mp (frontier_le_subset_eq continuous_fst continuous_const hz.2)
    have hzV : g z ∈ V := by rw [← z.eta,ht]; exact hz.1.2.2.2
    have e : p (g z) = F z := pg ⟨⟨bot_le,ht.le⟩,hz.1.2.2.1⟩
    rw [← e,← show (q (g z)).2 = i from hzV.2]
    exact (q.symm_apply_mk_proj hzV.1).symm
  · rw [closure_le_eq continuous_fst continuous_const] at hz
    exact ⟨⟨bot_le,hz.2⟩,hz.1.2.2.1⟩
  · apply q.continuousOn_invFun.comp (by fun_prop)
    simp_rw [not_le,q.target_eq]
    exact fun z hz => ⟨huv ⟨hu ⟨closure_lt_subset_le continuous_const continuous_fst hz.2,
      hz.1.1.2⟩,hz.1.2.1⟩,trivial⟩
  · rw [Function.comp_apply]
    split_ifs with hle
    · exact pg ⟨⟨bot_le,hle⟩,hz.2.2.1⟩
    · exact q.proj_symm_apply' (huv ⟨hu ⟨le_of_not_ge hle,hz.1.2⟩,hz.2.1⟩)
  · exact (ite_eq_left bot_le).trans (g0 b)

/-- top.coverings.homotopy-lifting.proof. Time is the first coordinate in Lean. -/
theorem lift (F : C(I × A,X)) (f : C(A,E)) (h : ∀ a, p (f a) = F (0,a)) :
    ∃! G : C(I × A,E), p ∘ G = F ∧ ∀ a, G (0,a) = f a := by
  choose N mem op g cg pg g0 using cylinder hp F f h
  have agree (a b : A) (hb : b ∈ N a) (s : I) : g b (s,b) = g a (s,b) := by
    have c (d : A) (hd : b ∈ N d) : Continuous (fun t : I => g d (t,b)) :=
      (cg d).comp_continuous (Continuous.prodMk_left b) fun _ => ⟨trivial,hd⟩
    exact congrFun (hp.eq_of_comp_eq (c b (mem b)) (c a hb)
      (funext fun t => (pg b (show (t,b) ∈ univ ×ˢ N b from ⟨trivial,mem b⟩)).trans
        (pg a ⟨trivial,hb⟩).symm) 0 ((g0 b b).trans (g0 a b).symm)) s
  let G (z : I × A) := g z.2 z
  have cont : Continuous G := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have nh := (isOpen_univ.prod (op z.2)).mem_nhds
      (show z ∈ univ ×ˢ N z.2 from ⟨trivial,mem _⟩)
    exact ((cg z.2).continuousAt nh).congr
      (mem_of_superset nh fun w hw => (agree z.2 w.2 hw.2 w.1).symm)
  have proj : p ∘ G = F := funext fun z => pg z.2 ⟨trivial,mem _⟩
  refine ⟨⟨G,cont⟩,⟨proj,fun a => g0 a a⟩,?_⟩
  rintro L ⟨pl,l0⟩
  refine DFunLike.ext _ _ fun ⟨s,a⟩ => ?_
  exact congrFun (hp.eq_of_comp_eq (L.continuous.comp (Continuous.prodMk_left a))
    (cont.comp (Continuous.prodMk_left a))
    (funext fun t => congrFun (pl.trans proj.symm) (t,a)) 0
    ((l0 a).trans (g0 a a).symm)) s

/-- top.coverings.homotopy-lifting.proof (a). Specialize the cylinder to a point. -/
theorem path (γ : C(I,X)) (e : E) (he : p e = γ 0) :
    ∃! g : C(I,E), p ∘ g = γ ∧ g 0 = e := by
  obtain ⟨G,⟨pg,g0⟩,_⟩ := lift hp (γ.comp (ContinuousMap.fst : C(I × Unit,I)))
    (.const Unit e) (fun _ => he)
  let g : C(I,E) := ⟨fun s => G (s,()),G.continuous.comp (Continuous.prodMk_left ())⟩
  have eq : p ∘ g = γ := funext fun s => congrFun pg (s,())
  refine ⟨g,⟨eq,g0 ()⟩,fun L h => DFunLike.ext' ?_⟩
  exact hp.eq_of_comp_eq L.continuous g.continuous (h.1.trans eq.symm) 0 (h.2.trans (g0 ()).symm)

/-- top.coverings.homotopy-lifting.proof (b). Both end tracks are constant. -/
theorem ends {γ δ : C(I,X)} (H : γ.HomotopicRel δ {0,1})
    (u v : C(I,E)) (pu : p ∘ u = γ) (pv : p ∘ v = δ) (h : u 0 = v 0) :
    u 1 = v 1 ∧ u.HomotopicRel v {0,1} := by
  obtain ⟨H⟩ := H
  obtain ⟨G,⟨pg,g0⟩,_⟩ := lift hp H.toContinuousMap u
    (fun s => (congrFun pu s).trans (H.apply_zero s).symm)
  have fixed (t : I) (s : I) (hs : s ∈ ({0,1} : Set I)) : G (t,s) = u s := by
    have eq (r : I) : p (G (r,s)) = γ s := (congrFun pg (r,s)).trans (H.prop r s hs)
    exact (hp.const_of_comp (G.continuous.comp (Continuous.prodMk_left s))
      (fun r r' => (eq r).trans (eq r').symm) t 0).trans (g0 s)
  have last : ∀ s, G (1,s) = v s := congrFun (hp.eq_of_comp_eq
    (G.continuous.comp (Continuous.prodMk_right 1)) v.continuous
    (funext fun s => ((congrFun pg (1,s)).trans (H.apply_one s)).trans (congrFun pv s).symm)
    0 ((fixed 1 0 (.inl rfl)).trans h))
  exact ⟨(fixed 1 1 (.inr rfl)).symm.trans (last 1),
    ⟨{ toContinuousMap := G, map_zero_left := g0, map_one_left := last, prop' := fixed }⟩⟩

end
end Arche.Lessons.Coverings.HomotopyLifting
