import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactCoinductionExactness
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SmoothFiniteCoinduction
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Equivariant functions on a product group -/

noncomputable section

open Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {G H B C V W : Type*} [Group G] [Group H] [Group B] [Group C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : B →* G) (j : C →* H) (σ : Representation ℂ B V) (τ : Representation ℂ C W)

local notation "D" => Representation.tprod (σ.comp (MonoidHom.fst B C))
  (τ.comp (MonoidHom.snd B C))
local notation "P" => Representation.tprod (MonoidHom.comp (coind i σ) (MonoidHom.fst G H))
  (MonoidHom.comp (coind j τ) (MonoidHom.snd G H))

set_option backward.isDefEq.respectTransparency false in
private def coinducedProductBilinear : coindV i σ →ₗ[ℂ] coindV j τ →ₗ[ℂ] coindV (i.prodMap j) D :=
  LinearMap.mk₂ ℂ (fun f h ↦ ⟨fun x ↦ f.val x.1 ⊗ₜ[ℂ] h.val x.2, by
    intro b x
    change f.val (i b.1 * x.1) ⊗ₜ[ℂ] h.val (j b.2 * x.2) =
      σ b.1 (f.val x.1) ⊗ₜ[ℂ] τ b.2 (h.val x.2)
    rw [f.property b.1 x.1, h.property b.2 x.2]⟩)
    (fun f h k ↦ Subtype.ext (funext fun x ↦ by
      exact TensorProduct.add_tmul _ _ _))
    (fun c f h ↦ Subtype.ext (funext fun x ↦ by
      exact (TensorProduct.smul_tmul' _ _ _).symm))
    (fun f h k ↦ Subtype.ext (funext fun x ↦ by
      exact TensorProduct.tmul_add _ _ _))
    (fun c f h ↦ Subtype.ext (funext fun x ↦ by
      exact TensorProduct.tmul_smul _ _ _))

/-- The tensor product of equivariant functions maps to the equivariant
functions of the product, compatibly with right translation.

-/
def coinducedProductIntertwiner : Representation.IntertwiningMap P (coind (i.prodMap j) D) :=
  ⟨TensorProduct.lift (coinducedProductBilinear i j σ τ), fun g ↦ by
    apply TensorProduct.ext'
    intro f h
    change TensorProduct.lift (coinducedProductBilinear i j σ τ)
        ((coind i σ) g.1 f ⊗ₜ[ℂ] (coind j τ) g.2 h) =
      (coind (i.prodMap j) D) g (TensorProduct.lift (coinducedProductBilinear i j σ τ)
        (f ⊗ₜ[ℂ] h))
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    rfl⟩

theorem coinducedProductIntertwiner_tmul (f : coindV i σ) (h : coindV j τ) (x : G × H) :
    (coinducedProductIntertwiner i j σ τ (f ⊗ₜ[ℂ] h)).val x = f.val x.1 ⊗ₜ[ℂ] h.val x.2 := by
  change (TensorProduct.lift (coinducedProductBilinear i j σ τ) (f ⊗ₜ[ℂ] h)).val x = _
  rw [TensorProduct.lift.tmul]
  rfl

end Langlands.RealCoveringGroups
