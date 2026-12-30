import ClassicalFPP.UnitaryMatrixCoordinates
import ClassicalFPP.LeviCompactTypeCorestriction
import ClassicalFPP.PairCoordinateTransport

/-! Change of rational coordinates for representations of U(p) × U(q). -/

noncomputable section
open WithConv TauCeti.GeneralLinear ClassicalFPP.SectionFour ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryCompactCoordinates

universe u
variable {A A' : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing A'] [HopfAlgebra ℝ A']
    {p q : ℕ} (C : UnitaryCompactCoordinates A p q) (D : UnitaryCompactCoordinates A' p q)

def coordinateHopf : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] UnitaryCompactCoordinateAlgebra p q :=
  BialgEquiv.ofAlgEquiv C.coordinate
    (AlgHom.ext fun x ↦ LinearMap.congr_fun C.counit x)
    (AlgHom.ext fun x ↦ LinearMap.congr_fun C.comul x)

def coordinateChange : (ℂ ⊗[ℝ] A) ≃ₐc[ℂ] (ℂ ⊗[ℝ] A') :=
  C.coordinateHopf.trans D.coordinateHopf.symm

local notation "φ" => C.coordinateChange D
local notation "Points" => WithConv ((ℂ ⊗[ℝ] A') →ₐ[ℂ] ℂ)

private theorem change_entry (x : UnitaryCompactCoordinateAlgebra p q) :
    (φ) (C.coordinate.symm x) = D.coordinate.symm x := by
  change D.coordinate.symm (C.coordinate (C.coordinate.symm x)) = _
  rw [AlgEquiv.apply_symm_apply]

theorem change_points (k : Points) :
    C.points (toConv (k.ofConv.comp (φ).toBialgHom.toAlgHom)) = D.points k := by
  apply Prod.ext
  · apply Units.ext
    apply Matrix.ext
    intro i j
    rw [C.topEvaluation, D.topEvaluation]
    exact congrArg k.ofConv (change_entry C D _)
  apply Units.ext
  apply Matrix.ext
  intro i j
  rw [C.bottomEvaluation, D.bottomEvaluation]
  exact congrArg k.ofConv (change_entry C D _)

def changeType (τ : CompactType A) : CompactType A' :=
  let S := (show LeviCompactType (ℂ ⊗[ℝ] A) from ⟨τ.dim,τ.action,τ.simple⟩).corestrict
    (φ).toBialgHom.toCoalgHom (φ).injective
  ⟨S.dim, S.action, S.simple⟩

private theorem change_action (τ : CompactType A) (k : Points) (v : Fin τ.dim → ℂ) :
    atPoint k.ofConv (C.changeType D τ).action v =
      atPoint (k.ofConv.comp (φ).toBialgHom.toAlgHom) τ.action v :=
  pairCoordinate_corestrict_atPoint (φ).toBialgHom τ.action k.ofConv v

theorem change_highest {τ : CompactType A} {μ : UnitaryWeight p q} (h : C.HasHighestWeight τ μ) :
    D.HasHighestWeight (C.changeType D τ) μ := by
  obtain ⟨a,b,ha,hb,v,hv,hd,hu⟩ := h
  refine ⟨a,b,ha,hb,v,hv,?_,?_⟩
  · intro k s t hs ht
    rw [change_action]
    exact hd (toConv (k.ofConv.comp (φ).toBialgHom.toAlgHom)) s t
      (by rw [change_points]; exact hs) (by rw [change_points]; exact ht)
  intro k hs ht
  rw [change_action]
  exact hu (toConv (k.ofConv.comp (φ).toBialgHom.toAlgHom))
    (by rw [change_points]; exact hs) (by rw [change_points]; exact ht)

theorem unique_of_change
    (h : ∀ (τ δ : CompactType A') (μ : UnitaryWeight p q),
      D.HasHighestWeight τ μ → D.HasHighestWeight δ μ →
      UnitaryMatrixCoordinates.CompactTypesEquivalent τ δ)
    (τ δ : CompactType A) (μ : UnitaryWeight p q)
    (hτ : C.HasHighestWeight τ μ) (hδ : C.HasHighestWeight δ μ) :
    UnitaryMatrixCoordinates.CompactTypesEquivalent τ δ := by
  obtain ⟨e,he⟩ := h _ _ _ (C.change_highest D hτ) (C.change_highest D hδ)
  exact ⟨e, ((corestrict_colinear_iff (φ).toBialgHom.toCoalgHom (φ).injective
    τ.action δ.action e.toLinearMap).mp he.symm).symm⟩

end ClassicalFPP.UnitaryCompactCoordinates
