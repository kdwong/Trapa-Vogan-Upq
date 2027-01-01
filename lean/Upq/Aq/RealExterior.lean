import Upq.Aq.FibreTensor
import Upq.Aq.IsotropicWedge

/-! # Exterior weights of the defining representation and its dual -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable (a : Axial p q h) (e : AllSlots q h ≃ Fin (p+q)) {m : ℕ}
variable {δ : ℤ}
attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 650000 in
theorem signed_weights [FiniteDimensional ℂ V] {D : Units q h V} {F : RingOf (AllSlots q h)}
    (hd : Fibre.Integral σ D) (hc : IsCharacter (Fibre.diagonal D) F)
    (hdδ : δ = 1 ∨ δ = -1) (hw : IsWedge T δ m) :
    Fibre.Integral σ (together D (a.units G T)) ∧
    IsCharacter (Fibre.diagonal (together D (a.units G T))) (F * exterior δ m) := by
  obtain ⟨f,hf⟩ := hw
  let e := Fintype.equivFinOfCardEq a.card
  let b := ((a.basis.reindex e).exteriorPower m).map f
  have hb (i : AllSlots q h) (S : Set.powersetCard (Fin (p+q)) m) :
      a.units G T i i (b S) = (WeylTensor.shift δ (WeylTensor.slots e S) i : ℂ) • b S := by
    rw [show b S = f _ from Module.Basis.map_apply _ f S,Axial.units,hf,a.signed_wedge_basis _ _ hdδ,map_smul]
  have : FiniteDimensional ℂ T.V := f.finiteDimensional
  constructor
  · apply Fibre.tensor_integral hd (a.bracket G T)
    intro v
    refine Submodule.span_mono ?_ ((Submodule.eq_top_iff'.mp b.span_eq) v)
    rintro _ ⟨S,rfl⟩
    exact ⟨_,fun i ↦ hb i S⟩
  rw [exterior_basis_sum e]
  apply hc.tensor _ b (fun S ↦ WeylTensor.shift δ (WeylTensor.slots e S))
  intro i S v
  rw [Fibre.diagonal,together_apply,hb,TensorProduct.add_tmul,TensorProduct.smul_tmul]

end Upq.Aq.Pf.Isotropic
end
