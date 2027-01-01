import Upq.OscillatorStage
import Upq.OrthogonalFrame

/-! # Contraction of the polynomial tensor with an oscillator vector -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule
namespace Tensor
variable (E : Tensor S r s V)

theorem metric_symm : (E.ω 1).IsSymm :=
  ⟨fun u v ↦ by simpa using E.symmetry 1 u v⟩

private theorem exists_contraction (z : V) (u : E.Y) :
    ∃ x, ∀ y, D.H.toForm y x = E.matrix 1 z (E.pure u y) := by
  induction z using E.induction with
  | hp v x =>
    exact ⟨E.ω 1 v u • x, fun y ↦ by rw [E.identity,map_smul,smul_eq_mul]⟩
  | hz => exact ⟨0,fun y ↦ by simp⟩
  | ha _ _ hx hy =>
    obtain ⟨x,hx⟩ := hx
    obtain ⟨y,hy⟩ := hy
    exact ⟨x+y,fun z ↦ by rw [map_add,hx,hy,map_add,LinearMap.add_apply]⟩
  | hs c _ hx =>
    obtain ⟨x,hx⟩ := hx
    exact ⟨conj c • x,fun y ↦ by rw [map_smul,hx,map_smulₛₗ,LinearMap.smul_apply]⟩

private theorem separates {x y : D.X.V} (h : ∀ v, D.H.toForm v x = D.H.toForm v y) :
    x = y := by
  apply sub_eq_zero.mp
  apply (D.G.nondegenerate D.X D.irr D.H D.lowest.1 D.norm).2
  intro v
  rw [map_sub,h,sub_self]

/-- The conjugate-linear identification of the invariant tensor with
a map out of the oscillator space is determined by the product pairing. -/
def contraction : V →ₗ⋆[ℂ] E.Y →ₗ[ℂ] D.X.V := by
  let T (z : V) (u : E.Y) := (E.exists_contraction z u).choose
  have ht (z u y) : D.H.toForm y (T z u) = E.matrix 1 z (E.pure u y) :=
    (E.exists_contraction z u).choose_spec y
  let L (z : V) : E.Y →ₗ[ℂ] D.X.V :=
    { toFun := T z
      map_add' := fun u v ↦ separates fun y ↦ by simp only [map_add,ht,LinearMap.add_apply]
      map_smul' := fun c u ↦ separates fun y ↦ by
        simp only [RingHom.id_apply,map_smul,ht,LinearMap.smul_apply] }
  have hl (z u y) : D.H.toForm y (L z u) = E.matrix 1 z (E.pure u y) :=
    (E.exists_contraction z u).choose_spec y
  exact { toFun := L
          map_add' := fun x y ↦ LinearMap.ext fun u ↦ separates fun v ↦ by
            rw [LinearMap.add_apply,map_add,hl,hl,hl,map_add,LinearMap.add_apply]
          map_smul' := fun c x ↦ LinearMap.ext fun u ↦ separates fun v ↦ by
            rw [LinearMap.smul_apply,map_smul,hl,hl,map_smulₛₗ,LinearMap.smul_apply] }

theorem contraction_apply (z : V) (u : E.Y) (y : D.X.V) :
    D.H.toForm y (E.contraction z u) = E.matrix 1 z (E.pure u y) :=
  (E.exists_contraction z u).choose_spec y

theorem contraction_pure (u v : E.Y) (x : D.X.V) :
    E.contraction (E.pure v x) u = E.ω 1 v u • x :=
  separates fun y ↦ by rw [E.contraction_apply,E.identity,map_smul,smul_eq_mul]

end Tensor
end Upq.Oscillator
end
