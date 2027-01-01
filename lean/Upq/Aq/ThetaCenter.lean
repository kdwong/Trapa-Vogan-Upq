import Upq.Aq.CentralLine

/-! # Infinitesimal character of cohomological induction from a principal series -/

noncomputable section
open ClassicalFPP ClassicalFPP.Representations CategoryTheory Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Vogan.Data
open Upq.Aq.BlockInduction
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 850000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {G : UnitaryPair p q}
  {B H : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing H] [HopfAlgebra ℂ H]
  {D : Data p q} {c : Chamber}
  (Q : G.coords.BlockInductionCoordinates D.layout B H)
  {Z : Representations.{0} Q.leviPair}

open ClassicalFPP.SectionFour Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- The action of the center commutes with every infinitesimal action. -/
theorem central_range {g V : Type} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (z : Subalgebra.center ℂ (U g)) (a : ℂ) :
    let S := LinearMap.range (lift ℂ d z.val - a • LinearMap.id)
    ∀ x v, v ∈ S → d x v ∈ S := by
  rintro S x _ ⟨v,rfl⟩
  refine ⟨d x v,?_⟩
  have he := congrArg (lift ℂ d)
    (Subalgebra.mem_center_iff.mp z.property (ι ℂ x))
  rw [map_mul,map_mul,lift_ι_apply] at he
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul]
  exact congrArg (· - a • d x v) (DFunLike.congr_fun he.symm v)

/-- Evaluation in the real principal series and at the parabolic
separates the stable image of the central operator. -/
theorem Principal.central (h : D.Standard) (hz : D.Principal c Q Z)
    {σ : Equiv.Perm (Fin (p+q))} (ho : D.Ordered (σ.trans Q.order)) :
    HasInfinitesimalCharacter (coind Q Z).action (centerValue (G := G) c (σ.trans Q.order)) := by
  obtain ⟨W,f,hf,hs⟩ := hz.evaluation Q
  obtain ⟨b,hb,he⟩ := Upq.Aq.Vogan.Data.evaluation Q Z
  intro z v
  let a := centerValue (G := G) c (σ.trans Q.order) z
  let L := lift ℂ (coind Q Z).action z.val - a • LinearMap.id
  have ht := central_range (coind Q Z).action z a
  have hL : LinearMap.range L = ⊥ := by
    apply he _ ht
    have hS : (LinearMap.range L).map b = ⊥ := by
      apply hs _ (Evaluation.stable Q hb ht)
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,map_sub,map_smul]
      exact sub_eq_zero.mpr (central_coefficient Q h hb hf ho z x)
    intro x hx
    exact (show b x ∈ (⊥ : Submodule ℂ Z.V) by rw [← hS]; exact ⟨_,hx,rfl⟩)
  exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.range_eq_bot.mp hL) v)

/-- No choice of chamber or cohomological degree is required. -/
theorem Standard.series_character (h : D.Standard) {n : ℕ}
    {Y : Representations.{0} G.pair} (hy : D.Series G c n Y) :
    ∃ e : Fin (p+q) ≃ D.Index, G.coords.HasMatrixInfinitesimalCharacter Y (row c e) := by
  obtain ⟨B,H,hB,hH,u,v,R,hY⟩ := hy
  obtain ⟨Z,hz,⟨t⟩⟩ := to_functor R hY
  obtain ⟨σ,ho⟩ := D.ordered_basis R.order
  have hc := (zuckermanDerived_hasInfinitesimalCharacter (normalized R).compact
    G.algebraic.preservesBracket R.ambientPairPresentation.preservesBracket
    G.coords.center_fixed (coind R Z) _ (Principal.central R h hz ho) n).comp_lieEquiv
      G.coords.lie.symm
  refine ⟨σ.trans R.order,unitaryMatrixInfinitesimalCharacter_pairIso G.coords t.symm _
    (unitaryMatrixInfinitesimalCharacter_of_projection G.coords _ _ ?_)⟩
  intro z w
  refine (hc z w).trans ?_
  have he : envelopingCenterMapOfLieEquiv G.coords.lie
      (envelopingCenterMapOfLieEquiv G.coords.lie.symm z) = z := by
    apply Subtype.ext
    exact (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ G.coords.lie).apply_symm_apply z.val
  rw [AlgHom.comp_apply,centerValue,AlgHom.comp_apply,he]

end Upq.Aq.Vogan.Data
end
