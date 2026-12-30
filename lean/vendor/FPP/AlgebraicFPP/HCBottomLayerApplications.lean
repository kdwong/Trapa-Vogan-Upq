import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel

/-! The transfer of two opposite signs from the selected Levi representation. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing

universe u w
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  [R : P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]

namespace BottomLayerInput

variable {C : BottomLayerCartan D Q} {X : HC.{u} R.pair}
  (I : BottomLayerInput C X) (h23 : Theorem23Statement P)

/-- Transfer two opposite signs from the prescribed lowest type and a
shifted type of the selected Levi module. The maps and their common
normalization come from Theorem 2.3. -/
theorem first_level_indefinite
    (H : InvariantHermitianForm (P := P) R X) (hH : H.Nondegenerate)
    (b : (I.selectedLevi h23).LeviForm) (hb : b.toForm.Nondegenerate)
    (σ : LeviCompactType B) (τ : CompactType A₀) (Δ : C.Weight)
    (hσ : σ.Occurs (I.selectedLevi h23).inducing.coaction)
    (hσweight : C.IsLeviHighestWeight σ ((I.selectedLevi h23).lowestWeight + Δ))
    (hdom : C.compactDominant (I.weight + Δ))
    (hτweight : D.IsHighestWeight τ (I.weight + Δ))
    (hneighbor : D.IsNeighbor I.lowestType τ)
    (u : (I.selectedLevi h23).lowestType.isotypic (I.selectedLevi h23).inducing.coaction) (v : σ.isotypic (I.selectedLevi h23).inducing.coaction)
    (hopposite : (b.toForm u u).re * (b.toForm v v).re < 0) :
    IndefiniteOn H.toForm (firstLevel (P := P) R D X) := by
  obtain ⟨c, hcnz, comparison⟩ := I.selectedLevi_signatures h23 H b hH hb
  obtain ⟨iU, _⟩ := (comparison (I.selectedLevi h23).lowestType 0 (I.selectedLevi h23).lowest.1
    (by simpa only [add_zero] using (I.selectedLevi h23).lowest.2.1)
    (by simpa only [add_zero] using I.dominant)).2 I.lowestType
    (by simpa only [add_zero] using I.highest)
  obtain ⟨iT, _⟩ := (comparison σ Δ hσ hσweight hdom).2 τ hτweight
  let x : X.obj.V := (iU.map u).val
  let y : X.obj.V := (iT.map v).val
  have hx : x ∈ firstLevel (P := P) R D X :=
    isotypic_le_firstLevel R X D I.lowest (Or.inl rfl) (iU.map u).property
  have hy : y ∈ firstLevel (P := P) R D X :=
    isotypic_le_firstLevel R X D I.lowest (Or.inr hneighbor) (iT.map v).property
  have hdiagX : (H.toForm x x).re = c * (b.toForm u u).re := by
    change (H.toForm (iU.map u : X.obj.V) (iU.map u : X.obj.V)).re = _
    rw [iU.form_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hdiagY : (H.toForm y y).re = c * (b.toForm v v).re := by
    change (H.toForm (iT.map v : X.obj.V) (iT.map v : X.obj.V)).re = _
    rw [iT.form_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hxy : (H.toForm x x).re * (H.toForm y y).re < 0 := by
    rw [hdiagX, hdiagY, mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hcnz) hopposite
  rcases (mul_neg_iff.mp hxy) with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · exact ⟨x, hx, y, hy, hp, hn⟩
  · exact ⟨y, hy, x, hx, hp, hn⟩

end BottomLayerInput

/-- A lowest space and a specified shifted space in a Levi factor,
identified with subspaces of the Levi representation selected by
Theorem 2.3. The two restrictions of the Levi form have a common scale. -/
structure LeviFactorRestriction {C : BottomLayerCartan D Q} {X : HC.{u} R.pair}
    (I : BottomLayerInput C X) (h23 : Theorem23Statement P)
    (b : (I.selectedLevi h23).LeviForm) {W : Type w} [AddCommGroup W] [Module ℂ W]
    (H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (U T : Submodule ℂ W) where
  shift : C.Weight
  leviType : LeviCompactType B
  ambientType : CompactType A₀
  occurs : leviType.Occurs (I.selectedLevi h23).inducing.coaction
  leviWeight : C.IsLeviHighestWeight leviType ((I.selectedLevi h23).lowestWeight + shift)
  dominant : C.compactDominant (I.weight + shift)
  ambientWeight : D.IsHighestWeight ambientType (I.weight + shift)
  neighbor : D.IsNeighbor I.lowestType ambientType
  lowestMap : U →ₗ[ℂ] (I.selectedLevi h23).lowestType.isotypic (I.selectedLevi h23).inducing.coaction
  shiftedMap : T →ₗ[ℂ] leviType.isotypic (I.selectedLevi h23).inducing.coaction
  scale : ℝ
  scale_ne : scale ≠ 0
  lowestForm : ∀ u : U, (b.toForm (lowestMap u) (lowestMap u)).re = scale * (H u u).re
  shiftedForm : ∀ v : T, (b.toForm (shiftedMap v) (shiftedMap v)).re = scale * (H v v).re

theorem LeviFactorRestriction.first_level_indefinite
    {C : BottomLayerCartan D Q} {X : HC.{u} R.pair} {I : BottomLayerInput C X}
    {h23 : Theorem23Statement P} {b : (I.selectedLevi h23).LeviForm}
    {W : Type w} [AddCommGroup W] [Module ℂ W] {H : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
    {U T : Submodule ℂ W} (r : LeviFactorRestriction I h23 b H U T)
    (HX : InvariantHermitianForm (P := P) R X) (hHX : HX.Nondegenerate) (hb : b.toForm.Nondegenerate)
    (u : U) (v : T) (hu : 0 < (H u u).re) (hv : (H v v).re < 0) :
    IndefiniteOn HX.toForm (firstLevel (P := P) R D X) := by
  refine I.first_level_indefinite h23 HX hHX b hb r.leviType r.ambientType r.shift r.occurs
    r.leviWeight r.dominant r.ambientWeight r.neighbor (r.lowestMap u) (r.shiftedMap v) ?_
  rw [r.lowestForm, r.shiftedForm, mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_self_pos.mpr r.scale_ne) (mul_neg_of_pos_of_neg hu hv)

end ClassicalFPP.ABPTV
