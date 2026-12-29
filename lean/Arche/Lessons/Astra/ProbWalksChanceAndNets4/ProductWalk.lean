import Arche.Lessons.Astra.ProbWalksChanceAndNets4.Transition

namespace Arche.Lessons.Astra.ProbWalksChanceAndNets4.ProductWalk

open Arche.Lessons.Next.N12Walks.GraphWalk
open Transition MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical

noncomputable section

variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {G : SimpleGraph V} [LF G] {a b : V} {X Y : ℕ → Ω → V}

def productGraph (G : SimpleGraph V) : SimpleGraph (V × V) where
  Adj x y := G.Adj x.1 y.1 ∧ G.Adj x.2 y.2
  symm := ⟨by intro x y h; exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x.1 h.1⟩

instance (G : SimpleGraph V) [LF G] : LF (productGraph G) where
  fin x := (LF.fin (G := G) x.1).prod (LF.fin (G := G) x.2)

theorem product_nb (x : V × V) :
    nb (productGraph G) x = nb G x.1 ×ˢ nb G x.2 := by
  ext y
  simp [productGraph]

theorem product_degree (x : V × V) :
    deg (productGraph G) x = deg G x.1 * deg G x.2 := by
  simp [deg, product_nb]

def paired (X Y : ℕ → Ω → V) (n : ℕ) (ω : Ω) : V × V := (X n ω, Y n ω)

def diag : Set (V × V) := {x | x.1 = x.2}

def Homogeneous (G : SimpleGraph V) : Prop := ∀ x y, ∃ e : G ≃g G, e x = y

theorem nb_transport {U : Type*} {H : SimpleGraph U} [LF H] (e : G ≃g H) (x : V) :
    (nb G x).map e.toEquiv.toEmbedding = nb H (e x) := by
  ext y
  rw [mem_map_equiv, mem_nb, mem_nb]
  change G.Adj x (e.symm y) ↔ H.Adj (e x) y
  rw [← e.map_adj_iff, RelIso.apply_symm_apply]

theorem degree_transport {U : Type*} {H : SimpleGraph U} [LF H] (e : G ≃g H) (x : V) :
    deg H (e x) = deg G x := by rw [deg, ← nb_transport e x, card_map]; rfl

theorem regular (h : Homogeneous G) (x y : V) : deg G x = deg G y := by
  obtain ⟨e, he⟩ := h x y
  rw [← he, degree_transport]

local instance : MeasurableSpace V := ⊤
local instance : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩

private theorem prefix_product [Countable V] (ind : IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ)
    (x : ℕ → V × V) (k : ℕ) :
    μ.real (Pre (paired X Y) x k) =
      μ.real (Pre X (fun n => (x n).1) k) * μ.real (Pre Y (fun n => (x n).2) k) := by
  let cylinder (h : ℕ → V) : Set (ℕ → V) := {v | ∀ m ≤ k, v m = h m}
  have measurable (h : ℕ → V) : MeasurableSet (cylinder h) := by
    simp only [cylinder, Set.ofPred_forall]
    exact .iInter fun m => .iInter fun _ => measurableSet_eq_fun (measurable_pi_apply m) measurable_const
  have event : Pre (paired X Y) x k =
      (fun ω n => X n ω) ⁻¹' (cylinder fun n => (x n).1) ∩
      (fun ω n => Y n ω) ⁻¹' (cylinder fun n => (x n).2) := by
    ext ω
    simp only [Pre, paired, mem_inter_iff, Set.mem_preimage, cylinder, Set.mem_ofPred_eq, Prod.ext_iff]
    exact ⟨fun h => ⟨fun m l => (h m l).1, fun m l => (h m l).2⟩,
      fun h m l => ⟨h.1 m l, h.2 m l⟩⟩
  rw [event, measureReal_def, ind.measure_inter_preimage_eq_mul _ _
    (measurable _) (measurable _), ENNReal.toReal_mul]
  rfl

theorem paired_walk [Countable V] (hx : IsWalk G a μ X) (hy : IsWalk G b μ Y)
    (ind : IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ) :
    IsWalk (productGraph G) (a, b) μ (paired X Y) where
  prob := hx.prob
  meas n z := by
    have e : {ω | paired X Y n ω = z} = {ω | X n ω = z.1} ∩ {ω | Y n ω = z.2} := by
      ext ω
      simp [paired, Prod.ext_iff]
    rw [e]
    exact (hx.meas n _).inter (hy.meas n _)
  start := by
    filter_upwards [hx.start, hy.start] with ω x y
    simp [paired, x, y]
  step := by
    intro k x z hz
    change μ.real (Pre (paired X Y) x k ∩ {ω | paired X Y (k + 1) ω = z}) =
      μ.real (Pre (paired X Y) x k) / ↑(deg (productGraph G) (x k))
    have lhs : Pre (paired X Y) x k ∩ {ω | paired X Y (k + 1) ω = z} =
        Pre (paired X Y) (Function.update x (k + 1) z) (k + 1) := (pre_update ..).symm
    rw [lhs, prefix_product ind, prefix_product ind, product_degree, Nat.cast_mul]
    have projections :
        (fun n => (Function.update x (k + 1) z n).1) =
            Function.update (fun n => (x n).1) (k + 1) z.1 ∧
        (fun n => (Function.update x (k + 1) z n).2) =
            Function.update (fun n => (x n).2) (k + 1) z.2 := by
      constructor <;> funext n <;> by_cases e : n = k + 1 <;> simp [e, Function.update_of_ne]
    rw [projections.1, projections.2, pre_update, pre_update]
    have xx := hx.step k (fun n => (x n).1) z.1 hz.1
    have yy := hy.step k (fun n => (x n).2) z.2 hz.2
    change μ.real (Pre X (fun n => (x n).1) k ∩ {ω | X (k + 1) ω = z.1}) =
      μ.real (Pre X (fun n => (x n).1) k) / deg G (x k).1 at xx
    change μ.real (Pre Y (fun n => (x n).2) k ∩ {ω | Y (k + 1) ω = z.2}) =
      μ.real (Pre Y (fun n => (x n).2) k) / deg G (x k).2 at yy
    rw [xx, yy]
    ring

theorem meeting_probability [Countable V] {Y : ℕ → Ω → V}
    (hx : IsWalk G a μ X) (hy : IsWalk G a μ Y)
    (ind : IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ)
    (positive : ∀ x, 0 < deg G x) (hom : Homogeneous G) (n : ℕ) :
    μ {ω | X n ω = Y n ω} = p G (2 * n) a a := by
  have := hx.prob
  have indn := ind.comp (measurable_pi_apply n) (measurable_pi_apply n)
  have stated : {ω | X n ω = Y n ω} = ⋃ z, {ω | X n ω = z} ∩ {ω | Y n ω = z} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    exact ⟨fun h => ⟨Y n ω, h, rfl⟩, fun ⟨_, hx, hy⟩ => hx.trans hy.symm⟩
  rw [stated, measure_iUnion]
  · rw [show 2 * n = n + n by omega, composition]
    apply tsum_congr
    intro z
    have e := indn.measure_inter_preimage_eq_mul {z} {z}
      (MeasurableSet.singleton z) (MeasurableSet.singleton z)
    change μ ({ω | X n ω = z} ∩ {ω | Y n ω = z}) =
      μ {ω | X n ω = z} * μ {ω | Y n ω = z} at e
    rw [e, at_time hx positive, at_time hy positive, symmetry (regular hom) n z a]
  · intro x y ne
    exact disjoint_left.mpr fun ω hx hy => ne (hx.1.symm.trans hy.1)
  · exact fun z => (hx.meas n z).inter (hy.meas n z)

def productIso (e : G ≃g G) : productGraph G ≃g productGraph G where
  toEquiv := e.toEquiv.prodCongr e.toEquiv
  map_rel_iff' := by intro x y; simp [productGraph, e.map_adj_iff]

end

end Arche.Lessons.Astra.ProbWalksChanceAndNets4.ProductWalk
