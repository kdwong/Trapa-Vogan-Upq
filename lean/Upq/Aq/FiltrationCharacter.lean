import Upq.Aq.ExteriorDiagonal

/-! # The character identity for the parabolic filtration -/

noncomputable section
open ClassicalFPP CategoryTheory
open ClassicalFPP.Representations
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {δ : ℤ} {m : ℕ}
open Finset
variable {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
variable (P : Parabolic G I) (e : α ≃ Fin (p+q))
attribute [local instance] restrictedFinite Parabolic.restrictQ_finite

def Weights (U : Representations.{0} P.N.parabolicPair) (F : RingOf α) : Prop :=
  IsCharacter (fun i ↦ U.action (coordinate P e i)) F

omit [Fintype α] [DecidableEq α] in
theorem filtered_weights (χ : Representations.{0} P.pair → RingOf α)
    (hχ : ∀ Z : Representations.{0} P.pair, FiniteDimensional ℂ Z.V →
      Weights P e (P.N.normalizedInflationFunctor.obj Z) (χ Z))
    {U l} (h : LeviFiltration P U l) : Weights P e U (l.map χ).sum := by
  induction h with
  | @nil U hs =>
    intro l
    rw [List.map_nil,List.sum_nil,map_zero]
    have hz : operators (fun i ↦ U.action (coordinate P e i)) l = 0 := by
      exact LinearMap.ext fun _ ↦ hs.elim _ _
    rw [hz,map_zero]
  | @step X Y hX hY Z l i f hi hf he hz _ ih =>
    have : FiniteDimensional ℂ (P.N.normalizedInflationFunctor.obj Z).V := hz
    rw [List.map_cons,List.sum_cons,add_comm]
    exact IsCharacter.add (B := fun a ↦ X.action (coordinate P e a)) ih (hχ Z hz)
      (linearMap i) (linearMap f) hi hf he
      (fun a v ↦ (morphism_intertwines i).1 _ _) (fun a v ↦ (morphism_intertwines f).1 _ _)

variable (U : Representations.{0} P.N.parabolicPair) (W : Representations.{0} G.pair)
  [FiniteDimensional ℂ W.V]

abbrev parabolicTensor := (P.dualTensorQ (restrictCompact P.N.compact W)).obj U

local instance parabolicFinite [FiniteDimensional ℂ U.V] :
    FiniteDimensional ℂ (parabolicTensor P U W).V :=
  inferInstanceAs (FiniteDimensional ℂ (U.V ⊗[ℂ] Module.Dual ℂ W.V))

set_option maxHeartbeats 850000 in
theorem tensor_weights [FiniteDimensional ℂ U.V] {F : RingOf α} (hF : Weights P e U F)
    (hw : IsWedge (finiteDualModule G.algebraic.separates W) δ m)
    (hd : δ = 1 ∨ δ = -1) :
    Weights P e (parabolicTensor P U W) (F * exterior δ m) := by
  obtain ⟨a,ha⟩ := hw
  let V := finiteDualModule G.algebraic.separates W
  have hfin : FiniteDimensional ℂ V.V := inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ W.V))
  let b : Module.Basis (Set.powersetCard (Fin (p+q)) m) ℂ V.V :=
    ((Pi.basisFun ℂ _).exteriorPower m).map a
  have hb (i) (S) : V.action (coordinate P e i).val (b S) =
      (shift δ (slots e S) i : ℂ) • b S := by
    rw [show b S = a _ from Module.Basis.map_apply _ a S,ha,wedge_basis P e hd,map_smul]
  let H : α → Module.End ℂ (U.V ⊗[ℂ] V.V) := fun i ↦ (parabolicTensor P U W).action (coordinate P e i)
  rw [exterior_basis_sum e]
  have ht := IsCharacter.tensor (V := U.V) (W := V.V) hF H b (fun S ↦ shift δ (slots e S))
  apply ht
  intro i S v
  change U.action (coordinate P e i) v ⊗ₜ[ℂ] b S +
    v ⊗ₜ[ℂ] V.action (coordinate P e i).val (b S) = _
  rw [hb,TensorProduct.add_tmul,TensorProduct.smul_tmul]

end Upq.Aq.Pf.WeylTensor
end
