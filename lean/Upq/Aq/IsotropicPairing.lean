import Upq.Aq.IsotropicProduct
import ClassicalFPP.SectionTenHaarPositive

/-! # The invariant Hermitian pairing between opposite parameters -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Chamber
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

open Axial RationalComodule Representations
variable {a : Axial p n h} {f : M.V →ₗ[ℂ] ℂ} {g : N.V →ₗ[ℂ] ℂ}
  (hf : Fibre.Map σ (a.units G M) (lineAction h σ γ ν) f)
  (hg : Fibre.Map σ (a.units G N) (lineAction h σ γ (-ν)) g)

local notation "I" => AllSlots n h
local notation "τ" => G.context.conjugation

open SectionTen

def pairing (f : M.V →ₗ[ℂ] ℂ) (g : N.V →ₗ[ℂ] ℂ) : M.V →ₗ⋆[ℂ] N.V →ₗ[ℂ] ℂ :=
  ((regularForm (τ).coordinate (average G)).comp (coefficient M f)).compl₂ (coefficient N g)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

include hf hg in
theorem opposite (Z : G.g) (x : M.V) (y : N.V) :
    pairing f g (M.action Z x) y = pairing f g x (-(N.action ((τ).lie Z) y)) := by
  have ht := average_action (T := productModule M N) (productLine f g) (product_density hf hg)
    ((τ).lie Z) (ConjugateSpace.of M.V x ⊗ₜ[ℂ] y)
  rw [on_product,(τ).involutive,map_add,product_coefficient,product_coefficient,map_add] at ht
  rw [map_neg]
  exact eq_neg_iff_add_eq_zero.mpr ht

theorem Induced.coefficient_ne {D : Units n h ℂ} (H : Induced a σ D M) (x : M.V) (hx : x ≠ 0) :
    coefficient M H.ev x ≠ 0 := by
  let S := LinearMap.ker (coefficient M H.ev)
  have hs : Compact.Stable (G.units M) S := by
    let _ := M.coaction
    let F := matrixCoefficientHom (B := ℂ ⊗[ℝ] G.A₀) H.ev
    intro i j e y hy
    rw [G.agreement M i j e]
    change F.toLinearMap (G.diff M.coaction i j y) = 0
    have h := differential_natural (G.root i j) F y
    have hz : F y = 0 := hy
    rw [hz,map_zero] at h
    exact h.symm
  have hz : S ≤ LinearMap.ker H.ev := by
    intro y hy
    have h := coefficient_point (T := M) H.ev y 1
    rw [show coefficient M H.ev y = 0 from hy,map_zero,map_one,atPoint_convOne] at h
    exact h.symm
  exact fun e ↦ hx (H.faithful hs hz e)

theorem Induced.positive {D : Units n h ℂ} (H : Induced a σ D M) (x : M.V) (hx : x ≠ 0) :
    0 < (pairing (M := M) (N := M) H.ev H.ev x x).re := by
  apply haar_positive (τ).coordinate G.points G.continuous G.separate _
    (coefficient M H.ev x) (H.coefficient_ne x hx)
  intro k u
  conv_rhs => rw [← G.real k,CoordinateConjugation.point_apply,Complex.conj_conj]

end Upq.Aq.Pf.Isotropic
end
