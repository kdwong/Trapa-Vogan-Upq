import AlgebraicFPP.Symplectic.NormalizedCoefficient

/-! The single evaluation on a block standard module before derived
Zuckerman induction. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

def inducingDifferential (x : Q.borel) : ℂ :=
  ∑ i, ((d.leviContent (Q.order i).1 + d.splitExponent (Q.order i) +
    d.splitRho (Q.order i) : ℝ) : ℂ) * ((Q.splitBasis⁻¹ : UnitaryMatrixLie p q) *
      C.lie (x : g) * (Q.splitBasis : UnitaryMatrixLie p q)) i i

/-- A coefficient which detects endomorphisms and transforms by the
inducing character times the radical determinant. -/
structure Evaluation (M : Representations.{0} Q.ambientPair) where
  line : Representations.{0} Q.borelPair
  map : M.V →ₗ[ℂ] line.V
  detects : ∀ f : M.V →ₗ[ℂ] M.V, M.Intertwines M f → (∀ v, map (f v) = 0) → f = 0
  eigen : ∀ (X : Q.parabolic) (Y : Q.borel), (Q.projection X : g) = Y.val →
    ∀ v, map (M.action X.val v) =
      (Q.inducingDifferential Y + LinearMap.trace ℂ Q.radical (Q.radicalAction X)) • map v

theorem evaluation_exists (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z)
    (W : Representations.{0} Q.parabolicPair) (hW : Q.IsNormalizedInflation Z W)
    (M : Representations.{0} Q.ambientPair) (hM : IsCoinduced Q.parabolic.incl W M) :
    Nonempty (Q.Evaluation M) := by
  obtain ⟨L,N,j,hL,hN,hj⟩ := hZ
  obtain ⟨b,hb⟩ := hN.separating
  obtain ⟨e,he,hc⟩ := hW
  obtain ⟨a,ha⟩ := hM.separating
  let t := e.symm.toLinearMap.comp a
  refine ⟨⟨L,b.comp (j.comp t),?_,?_⟩⟩
  · intro f hf hz
    have hg : IntertwinesRestriction Q.parabolic.incl LinearMap.id M W (a.comp f) := by
      refine ⟨fun x v ↦ ?_,?_⟩
      · change a (f (M.action (Q.parabolic.incl x) v)) = W.action x (a (f v))
        exact (congrArg a (hf.1 (Q.parabolic.incl x) v)).trans (ha.1.1 x (f v))
      rw [← LinearMap.comp_assoc,ha.1.2,LinearMap.comp_assoc,hf.2,
        ← LinearMap.comp_assoc,← TensorProduct.map_comp,LinearMap.comp_id]
    obtain ⟨T,hT⟩ := normalized_image (Q := Q) e he hc (a.comp f) hg
    have hzero : T.inclusion = 0 := by
      apply IsZuckerman.separating Q.splitCompactRestriction hj hb
      intro v
      have hv : T.inclusion v ∈ LinearMap.range T.inclusion := ⟨v,rfl⟩
      rw [hT] at hv
      obtain ⟨u,hu⟩ := hv
      rw [← hu]
      exact hz u
    apply ha.2 M f hf
    intro v
    have hv : t (f v) ∈ LinearMap.range T.inclusion := by
      rw [hT]
      exact ⟨v,rfl⟩
    rw [hzero,LinearMap.range_zero] at hv
    exact e.symm.injective ((show t (f v) = 0 from hv).trans e.symm.map_zero.symm)
  intro X Y hXY v
  have ht : t (M.action X.val v) = Z.action (Q.projection X) (t v) +
      LinearMap.trace ℂ Q.radical (Q.radicalAction X) • t v := by
    apply e.injective
    rw [← he]
    change e (e.symm (a (M.action (Q.parabolic.incl X) v))) =
      W.action X (e (e.symm (a v)))
    rw [e.apply_symm_apply,e.apply_symm_apply,ha.1.1]
  have hy : Q.projection X = LieSubalgebra.inclusion Q.borel_le Y := Subtype.ext hXY
  have ht' := hj.1.1 (LieSubalgebra.inclusion Q.borel_le Y) (t v)
  change j (Z.action (LieSubalgebra.inclusion Q.borel_le Y) (t v)) =
    N.action (LieSubalgebra.inclusion Q.borel_le Y) (j (t v)) at ht'
  change b (j (t (M.action X.val v))) = _ • b (j (t v))
  rw [ht,hy,map_add,map_smul,ht',map_add,map_smul,hb.1.1,hL.2.1,add_smul] <;> rfl

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
