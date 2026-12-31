import Upq.Aq.TensorSeries
import Upq.Aq.ExteriorAction

/-! # Exterior tensor products on the free group of irreducible characters -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
variable {p q : ℕ} {G : UnitaryPair p q} {δ : ℤ} {m : ℕ}
  {W X : Representations.{0} G.pair}

theorem exterior_product (hw : IsWedge W δ m) (X : Representations.{0} G.pair) :
    ExteriorTensor G δ m X (tensorProduct W X G.algebraic.separates) := by
  obtain ⟨e,he⟩ := hw
  refine ⟨TensorProduct.congr e (LinearEquiv.refl ℂ X.V),fun z v x ↦ ?_⟩
  refine (tensorProduct_action_tmul W X G.algebraic.separates z (e v) x).trans ?_
  rw [he]
  exact (map_add (TensorProduct.congr e (LinearEquiv.refl ℂ X.V))
    (LieCochain.exteriorAction (defining G δ z) m v ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] X.action z x)).symm

theorem exterior_series (hw : IsWedge W δ m) (U : SimpleObject G) :
    ∃ A, Series G ((tensorRight W G.algebraic.separates).obj U.val) A := by
  have : FiniteDimensional ℂ W.V := hw.choose.finiteDimensional
  obtain ⟨A,hA⟩ := tensor_series W U.property.1 U.property.2
  obtain ⟨e⟩ := tensor_wedge_iso hw (exterior_product hw U.val)
  exact ⟨A,hA.of_iso e.symm⟩

/-- Isomorphic simple modules give the same composition class after tensoring. -/
theorem exterior_map (G : UnitaryPair p q) (δ : ℤ) (m : ℕ) :
    ∃ T : Virtual G →+ Virtual G, δ = 1 ∨ δ = -1 → ∀ U : SimpleObject G,
      ∃ Y, ExteriorTensor G δ m U.val Y ∧ Series G Y (T (singletonClass G U)) := by
  by_cases hd : δ = 1 ∨ δ = -1
  · obtain ⟨W,hw⟩ := defining_wedge G hd m
    choose A hA using exterior_series hw
    let f : Class G → Virtual G := Quot.lift A (by
      rintro U V ⟨e⟩
      exact (hA U).unique ((hA V).of_iso ((tensorRight W G.algebraic.separates).mapIso e)))
    refine ⟨(Finsupp.lift (Virtual G) ℤ _ f).toAddMonoidHom,fun _ U ↦ ?_⟩
    obtain ⟨e⟩ := tensor_wedge_iso hw (exterior_product hw U.val)
    refine ⟨_,exterior_product hw U.val,?_⟩
    rw [LinearMap.toAddMonoidHom_coe,singletonClass,Finsupp.lift_apply,
      Finsupp.sum_single_index (by simp),one_smul]
    exact (hA U).of_iso e
  exact ⟨0,fun h ↦ (hd h).elim⟩

def exteriorOperation (G : UnitaryPair p q) : Exterior G where
  tensor δ m := (exterior_map G δ m).choose
  factors δ hd m := (exterior_map G δ m).choose_spec hd

end Upq.Aq.Pf.WeylTensor
end
