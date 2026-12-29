import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Image
import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Two

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Addition

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Prism Point Absolute Image Two

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

variable (T : Chart (n+1))

lemma three (τ : C(Δ (n+3),X)) (f : Fin (n+3) → Disk x (n+2))
    (faces : ∀ i, τ.comp (face i) = (f i).1)
    (w : ∀ i, i ≠ i₀ n → i ≠ i₁ n → i ≠ i₂ n → f i = emptyDisk x _) :
    image (f (i₀ n)) + image (f (i₂ n)) = image (f (i₁ n)) := by
  unfold Image.image
  rw [← map_add]
  refine (project_eq _ _).mpr ⟨normalized x τ,?_⟩
  rw [bd_normal,map_add,raw_z,raw_z,raw_z]
  simp only [faces]
  rw [← Finset.sum_subset (Finset.subset_univ ({i₀ n,i₁ n,i₂ n} : Finset _)) (by
    intro i _ z
    simp at z
    rw [w i z.1 z.2.1 z.2.2]
    simp [emptyDisk,norm_const])]
  have c : i₀ n ∉ ({i₁ n, i₂ n} : Finset _) :=
    fun m => (Finset.mem_insert.mp m).elim ne01 (fun v => ne02 (Finset.mem_singleton.mp v))
  have d : i₁ n ∉ ({i₂ n} : Finset _) := fun m => ne12 (Finset.mem_singleton.mp m)
  rw [Finset.sum_insert c,Finset.sum_insert d,Finset.sum_singleton,
    show (i₀ n).val = 0 from rfl,show (i₁ n).val = 1 from rfl,
    show (i₂ n).val = 2 from rfl,pow_zero,pow_one,neg_one_sq,one_smul,one_smul,neg_one_smul]
  abel

theorem addition (p q : π_ (n+1) X x) :
    hurewicz T (p*q) = hurewicz T p + hurewicz T q := by
  obtain ⟨rev,e⟩ := binary (x := x) T
  have go (a b : π_ (n+1) X x) : hurewicz T (ordered rev a b) = hurewicz T a + hurewicz T b := by
    obtain ⟨u,rfl⟩ := represent T a
    obtain ⟨v,rfl⟩ := represent T b
    obtain ⟨τ,f,d,ha,hb,w⟩ := Two.join u v
    rw [← ha,← hb,← e f τ d w,on_class,on_class,on_class]
    exact (three τ f d w).symm
  cases rev with
  | false => exact go p q
  | true => exact (go q p).trans (add_comm _ _)

def hMap (x : X) : (π_ (n+1) X x) →* Multiplicative (HAbs ℤ X (n+1)) where
  toFun p := Multiplicative.ofAdd (hurewicz T p)
  map_one' := by
    have e : (1 : π_ (n+1) X x) = piClass T (emptyDisk x _) := rfl
    change Multiplicative.ofAdd (hurewicz T _) = 1
    rw [e,on_class,image_null]; rfl
  map_mul' p q := congrArg Multiplicative.ofAdd (addition T p q)
