import Upq.CofactorContinuous
import Upq.PositionRegular
import Upq.AuxiliaryTensorMap

/-! # Naturality of the polynomial inverse -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n : ℕ} {A : Order n} {L M : Space n} {D : Rows}
variable {u v γ : Weight n} {x : L.Bundle} {i j k s : Fin n} {z t : ℝ}
namespace Order

theorem Off.surj (hz : A.Off z) (L : Space n) : Function.Surjective (A.P L z) :=
  LinearMap.surjective_of_injective (hz.injective L)

theorem P_adjugate (A : Order n) (L : Space n) (t : ℝ) (x : L.Bundle) :
    A.P L t (A.adjugate L t x) = (A.delta t:ℂ) • x := by
  refine A.off_ext ((A.P_continuous L).comp
    (continuous_id.prodMk (A.adjugate_cont L (continuous_const (y := x)))))
    ((Complex.continuous_ofReal.comp A.delta_continuous).smul continuous_const) ?_ t
  intro z hz
  obtain ⟨y,rfl⟩ := hz.surj L x
  change A.P L z (A.adjugate L z (A.P L z y)) = _
  rw [adjugate_P,map_smul]
  rfl

theorem adjugate_weight (hl : L.Rational) (hx : x ∈ L.defining.weight A.γ) (t : ℝ) :
    A.adjugate L t x ∈ L.defining.weight A.γ := by
  intro i
  have h := A.adjugate_cont L (continuous_const (y := x))
  refine A.off_ext ((L.defining.E i i).continuous_of_finiteDimensional.comp h)
    ((continuous_const (y := (A.γ i:ℂ))).smul h) ?_ t
  intro z hz
  obtain ⟨y,hy,rfl⟩ := hz.solve hl hx
  change L.defining.E i i (A.adjugate L z (A.P L z y)) = (A.γ i:ℂ) • A.adjugate L z (A.P L z y)
  simp only [adjugate_P,map_smul,hy i,smul_comm (A.delta z:ℂ)]

theorem tensor_adjugate (A : Order n) (L M : Space n) (f : L.V →ₗ[ℂ] M.V)
    (hf : ∀ i j v, M.E i j (f v) = f (L.E i j v)) (t : ℝ) (x : L.Bundle) :
    A.adjugate M t (L.tensorMap M f x) = L.tensorMap M f (A.adjugate L t x) := by
  refine A.off_ext (A.adjugate_cont M continuous_const)
    ((L.tensorMap M f).continuous_of_finiteDimensional.comp
      (A.adjugate_cont L (continuous_const (y := x)))) ?_ t
  intro z hz
  obtain ⟨y,rfl⟩ := hz.surj L x
  change A.adjugate M z (L.tensorMap M f (A.P L z y)) =
    L.tensorMap M f (A.adjugate L z (A.P L z y))
  rw [← Space.tensor_polynomial f hf,adjugate_P,adjugate_P,map_smul]

end Order
end Upq.Angular
