import Upq.Aq.ParabolicFiltration
import Upq.Aq.WedgeModule
import Upq.Aq.SeriesExact

/-! # Exterior tensor products on composition classes -/

noncomputable section
open ClassicalFPP CategoryTheory
open ClassicalFPP.Representations
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.WeylTensor
variable {p q : ℕ} {G : UnitaryPair p q} {I : Columns} {δ : ℤ} {m : ℕ}

/-- The exterior power, presented as a finite contragredient. -/
theorem wedge_exists (hd : δ = 1 ∨ δ = -1) (m : ℕ) :
    ∃ (W : Representations.{0} G.pair) (_hf : FiniteDimensional ℂ W.V),
      IsWedge (finiteDualModule G.algebraic.separates W) δ m := by
  obtain ⟨V,a,ha⟩ := defining_wedge G hd m
  have hf : FiniteDimensional ℂ V.V := a.finiteDimensional
  let r := finiteDualModuleBidualIso G.algebraic.separates V
  let b := ((forgetLinear (P := G.pair)).mapIso r).toLinearEquiv
  refine ⟨finiteDualModule G.algebraic.separates V,inferInstance,a.trans b,fun x v ↦ ?_⟩
  exact (((morphism_intertwines r.hom).1 x (a v)).symm.trans (congrArg b (ha x v)))

abbrev ambientTensor (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V] :=
  tensorRight (finiteDualModule G.algebraic.separates W) G.algebraic.separates

variable (P : Parabolic G I)

local instance restrictedFinite (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V] :
    FiniteDimensional ℂ (restrictCompact P.N.compact W).V :=
  inferInstanceAs (FiniteDimensional ℂ W.V)

abbrev restrictedTensor (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V] :=
  tensorRight (finiteDualModule P.N.ambientPresentation.separates
    (restrictCompact P.N.compact W)) P.N.ambientPresentation.separates

abbrev derived (n : ℕ) :=
  zuckermanDerived (Q := P.N.ambientPair) G.algebraic.preservesBracket
    P.N.ambient_bracket P.N.compact.coordinate.toCoalgHom.toLinearMap n

/-- Tensor on composition series, prior to induction. -/
def Acts (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V]
    (T : Virtual G →+ Virtual G) : Prop :=
  ∀ {X A}, Series G X A → Series G ((ambientTensor W).obj X) (T A)

theorem tensor_wedge_iso {V X Y : Representations.{0} G.pair}
    (hv : IsWedge V δ m) (hy : ExteriorTensor G δ m X Y) :
    Nonempty (Y ≅ tensorProduct X V G.algebraic.separates) := by
  obtain ⟨e,he⟩ := hv
  obtain ⟨r,hr⟩ := hy
  let a := TensorProduct.congr e (LinearEquiv.refl ℂ X.V)
  let b := a.trans (TensorProduct.comm ℂ V.V X.V)
  let f := r.symm.trans b
  have hf (v w) : f (r (v ⊗ₜ[ℂ] w)) = w ⊗ₜ[ℂ] e v := by
    simp [f,b,a]
  refine ⟨isoOfLinearEquiv f (CompactProduct.intertwines G _ ?_)⟩
  intro x y
  obtain ⟨z,rfl⟩ := r.surjective y
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv]
  | tmul v w =>
    change f (Y.action x _) = (tensorProduct X V G.algebraic.separates).action x (f _)
    rw [hr,map_add,map_add,hf,hf,hf,tensorProduct_action_tmul,he,add_comm]

theorem exterior_acts (T : Exterior G) (W : Representations.{0} G.pair) [FiniteDimensional ℂ W.V]
    (hw : IsWedge (finiteDualModule G.algebraic.separates W) δ m)
    (hd : δ = 1 ∨ δ = -1) : Acts W (T.tensor δ m) := by
  intro X A h
  let R := ambientTensor W
  induction h with
  | nil hs =>
    rw [map_zero]
    exact Series.nil ((zero_iff _).mp (R.map_isZero ((zero_iff _).mpr hs)))
  | @cons X Y A U i f hi hf he h ih =>
    obtain ⟨Z,hZ,hz⟩ := T.factors δ hd m U
    obtain ⟨e⟩ := tensor_wedge_iso hw hZ
    have hS : ExactPair (R.map i) (R.map f) := by
      let S := ShortComplex.mk i f (by
        apply hom_ext
        rw [linearMap_comp,linearMap_zero,← LinearMap.range_le_ker_iff,he])
      have hs := (shortComplex_exact_iff_range S).mpr he
      exact ⟨Module.Flat.rTensor_preserves_injective_linearMap (linearMap i) hi,
        LinearMap.rTensor_surjective _ hf,
        (shortComplex_exact_iff_range (S.map R)).mp (hs.map R)⟩
    rw [map_add]
    exact hS.add ih (hz.of_iso e.symm)

end Upq.Aq.Pf.WeylTensor
end
