import Upq.RadialStep
import Upq.RadialRegularity

/-! # The triangular equations for both passages in (56) -/

noncomputable section
open LinearMap
namespace Upq.Angular.Order
open Hermitian
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : Order n} {π : Fin n → Module.End ℂ V} {K D E : Module.End ℂ V}
    {ν h : Fin n → ℝ} {r : ℝ}

def radialReturn (A : Order n) (π : Fin n → Module.End ℂ V) (K : Module.End ℂ V)
    (ν h : Fin n → ℝ) (r : ℝ) :=
  radialProduct π K (fun i ↦ r+ν i+h i) A.labels.reverse *
  radialProduct π K (fun i ↦ r-ν i+h i) A.labels

theorem RadialBlocks.equation (b : A.RadialBlocks π D E K ν h)
    (ht : ∀ i, 0 < r-ν i+h i) (x : V) :
    let y := radialProduct π K (fun i ↦ r-ν i+h i) A.labels x
    (r:ℂ) • y - E y = (r:ℂ) • x - D x := by
  dsimp only
  apply b.parts.ext
  intro i
  obtain ⟨l,w,he⟩ := List.append_of_mem (A.labels_all i)
  have ho := A.labels_sorted
  rw [he,List.pairwise_append,List.pairwise_cons] at ho
  have hl (j) (hj : j ∈ l) : A.earlier j i := ho.2.2 j hj i List.mem_cons_self
  have hw (j) (hj : j ∈ w) : A.reverse.earlier j i :=
    (A.reverse_earlier _ _).mpr (ho.2.1.1 j hj)
  rw [he,radial_append,radialProduct,Module.End.mul_apply,Module.End.mul_apply,
    b.lower.unchanged b.parts hw,b.eliminate r rfl (ht i),b.upper.unchanged b.parts hl]

theorem RadialBlocks.return_equation (b : A.RadialBlocks π D E K ν h)
    (ht : ∀ i, 0 < r-ν i+h i) (hu : ∀ i, 0 < r+ν i+h i) (x : V) :
    passagePoly D E r (A.radialReturn π K ν h r x) +
      ((2*r : ℝ):ℂ) • K (A.radialReturn π K ν h r x) = passagePoly D E r x := by
  let y := radialProduct π K (fun i ↦ r-ν i+h i) A.labels x
  apply passage_equation b.difference (b.equation ht x)
  have hh := b.reverse.equation (r := r) (fun i ↦ by simpa using hu i) y
  simpa only [Pi.neg_apply,sub_neg_eq_add,LinearMap.neg_apply,labels_reverse,
    radialReturn,Module.End.mul_apply,y] using hh

end Upq.Angular.Order
