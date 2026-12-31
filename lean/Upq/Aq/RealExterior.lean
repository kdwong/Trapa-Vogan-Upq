import Upq.Aq.FibreTensor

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

theorem Axial.signed_diagonal_basis (G : UnitaryPair p q) (hd : δ = 1 ∨ δ = -1) (i : AllSlots q h) (k : Fin (p+q)) :
    defining G δ (a.root G i i) (a.basis.reindex e k) =
      (if e i = k then (δ:ℂ) else 0) • a.basis.reindex e k := by
  have he : G.coords.lie (a.root G i i) = a.matrix i i := G.coords.lie.apply_symm_apply _
  have ht : (a.matrix i i).transpose = a.matrix i i := by
    ext u v
    cases i <;> simp [matrix,dual,Matrix.vecMulVec,mul_comm,mul_left_comm]
  simp only [defining,he,ht]
  rcases hd with rfl|rfl <;>
    simp only [if_true,show (-1:ℤ) ≠ 1 by decide,if_false,LinearMap.neg_apply,Module.Basis.reindex_apply,Axial.basis_apply,
    Axial.matrix,Matrix.mulVecLin_apply,Matrix.vecMulVec_mulVec,a.dual_vector,
    Equiv.eq_symm_apply]
  all_goals by_cases h : e i = k
  all_goals first | subst k; simp | simp [h]

theorem Axial.signed_wedge_basis (G : UnitaryPair p q) (hd : δ = 1 ∨ δ = -1) (i : AllSlots q h)
    (S : Set.powersetCard (Fin (p+q)) m) :
    LieCochain.exteriorAction (defining G δ (a.root G i i)) m
      ((a.basis.reindex e).exteriorPower m S) =
      (WeylTensor.shift δ (slots e S) i : ℂ) • (a.basis.reindex e).exteriorPower m S := by
  rw [LieCochain.exteriorAction_eigenbasis _ _ _ (a.signed_diagonal_basis e G hd i)]
  by_cases h : e i ∈ S.val <;> simp [WeylTensor.shift,slots,h]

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
      a.units G T i i (b S) = (WeylTensor.shift δ (slots e S) i : ℂ) • b S := by
    rw [show b S = f _ from Module.Basis.map_apply _ f S,Axial.units,hf,a.signed_wedge_basis _ _ hdδ,map_smul]
  have : FiniteDimensional ℂ T.V := f.finiteDimensional
  constructor
  · apply Fibre.tensor_integral hd (a.bracket G T)
    intro v
    refine Submodule.span_mono ?_ ((Submodule.eq_top_iff'.mp b.span_eq) v)
    rintro _ ⟨S,rfl⟩
    exact ⟨_,fun i ↦ hb i S⟩
  rw [exterior_basis_sum e]
  apply hc.tensor _ b (fun S ↦ WeylTensor.shift δ (slots e S))
  intro i S v
  rw [Fibre.diagonal,together_apply,hb,TensorProduct.add_tmul,TensorProduct.smul_tmul]

end Upq.Aq.Pf.Isotropic
end
