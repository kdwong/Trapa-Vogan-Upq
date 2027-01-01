import Upq.Aq.IsotropicIntegral

/-! # Invariance of the integral of an induced density -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Chamber
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

open Axial RationalComodule CompactHecke TauCeti.Comodule
local notation "B" => (ℂ ⊗[ℝ] G.A₀)
local notation "I" => AllSlots n h
local notation "τ" => G.context.conjugation

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The integral of the differential of a section of the density
bundle vanishes, including in real rank zero. -/
theorem average_action {a : Axial p n h} (f : T.V →ₗ[ℂ] ℂ)
    (hf : ∀ i j, level σ i ≤ level σ j → ∀ v,
      f (a.units G T i j v) = if i = j then 2 * (halfModulus σ i : ℂ) * f v else 0)
    (Z : G.g) (v : T.V) :
    average G (coefficient T f (T.action Z v)) = 0 := by
  choose D hd using a.compactRoot_tangent G
  let r := fun i j ↦ compactLeftDifferential (D i j)
    (adjointCoefficient G (entry a G i j) Z * coefficient T f v)
  have e : coefficient T f (T.action Z v) =
      ∑ i, ∑ j, if level σ j < level σ i then r i j else 0 := by
    apply G.separate
    intro k
    let Y := atPoint (G.points k).ofConv G.pair.adjoint Z
    let w := atPoint (G.points k).ofConv T.coaction v
    let F := f.comp (T.action.toLinearMap.flip w)
    have hF : a.Density G σ F (f w) := fun i j hij ↦ hf i j hij w
    rw [coefficient_point,T.atPoint_action]
    refine (hF.identity Y).trans ?_
    simp only [map_sum,apply_ite (G.points k).ofConv,map_zero,r,product_derivative,hd]
    rfl
  rw [e]
  simp only [map_sum,apply_ite (average G),map_zero,r,average_derivative,ite_self,sum_const_zero]

end Upq.Aq.Pf.Isotropic
end
