import ClassicalFPP.SimpleCompactSign
import ClassicalFPP.SectionFiveResidualTransfer
import AlgebraicFPP.PairNormalization

/-! A single choice of sign makes the whole compact type positive when it occurs once. -/
noncomputable section
open Representation WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {γ : PairConjugation P} {X : Representations.{0} P}

def CompactType.OccursOnce {V : Type} [AddCommGroup V] [Module ℂ V]
    (δ : CompactType A) (ρ : RationalRepresentation A V) : Prop :=
  letI := δ.action
  letI := ρ
  Module.finrank ℂ (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin δ.dim → ℂ) V) = 1

namespace Representations.InvariantHermitianForm

theorem positive_type_of_vector (G : X.InvariantHermitianForm γ)
    (pts : SectionFive.CompactRealization γ)
    (τ : CompactType A) (hm : τ.OccursOnce X.coaction)
    (u : X.V) (hu : u ∈ τ.isotypic X.coaction) (hpos : 0 < (G.toForm u u).re) :
    ∀ v ∈ τ.isotypic X.coaction, v ≠ 0 → 0 < (G.toForm v v).re := by
  obtain ⟨ε,hs,hc,hr⟩ := pts
  letI := τ.action
  letI := X.coaction
  let δ := (pointRepresentation τ.action).comp ε
  let ρ := (pointRepresentation X.coaction).comp ε
  letI : Representation.IsIrreducible δ := restriction_irreducible ε hs τ.action τ.simple
  have he : ClassicalFPP.isotypic δ ρ = τ.isotypic X.coaction :=
    (restriction_isotypic ε hs τ.action X.coaction).trans (τ.evaluation_range X.coaction)
  have hd : Module.finrank ℂ (Representation.IntertwiningMap δ ρ) = 1 :=
    (restrictionHomEquiv ε hs τ.action X.coaction).finrank_eq.symm.trans hm
  obtain ⟨p,hp,hi,hp'⟩ := exists_positive_invariant_form_of_compactPoints ε hc τ.action
  rw [← he] at hu ⊢
  apply isotypic_positive_of_multiplicity_one δ ρ hd p hp hp' hi G.toForm _ u hu hpos
  intro k v w
  exact (show G.toForm (atPoint (ε k).ofConv X.coaction v)
      (atPoint (ε k).ofConv X.coaction w) = G.toForm v w by
    simpa only [hr] using G.compactInvariant (ε k) v w)

theorem normalize_on_simple_type (G : X.InvariantHermitianForm γ)
    (pts : SectionFive.CompactRealization γ) (hi : X.IsIrreducible)
    (hG : G.toForm.Nondegenerate)
    (τ : CompactType A) (ho : τ.Occurs X.coaction) (hm : τ.OccursOnce X.coaction) :
    ∃ H : X.InvariantHermitianForm γ, H.toForm.Nondegenerate ∧
      (H.toForm = G.toForm ∨ H.toForm = -G.toForm) ∧
      ∀ v ∈ τ.isotypic X.coaction, v ≠ 0 → 0 < (H.toForm v v).re := by
  have hn : G.toForm ≠ 0 := by
    intro h
    letI := hi.1
    obtain ⟨v,hv⟩ := exists_ne (0 : X.V)
    exact hv (hG.1 _ (fun w ↦ by rw [h]; rfl))
  have hu : ∃ u : X.V, u ∈ τ.isotypic X.coaction ∧ G.toForm u u ≠ 0 := by
    obtain ⟨ε,hs,hc,hr⟩ := pts
    exact pair_occurring_type_has_nonisotropic_vector ε hs hr G hc hi hn τ ho
  obtain ⟨u,hu,hnz⟩ := hu
  have him := Complex.conj_eq_iff_im.mp (G.hermitian.eq u u)
  have hne : (G.toForm u u).re ≠ 0 := fun h ↦ hnz (Complex.ext h him)
  rcases lt_or_gt_of_ne hne with h|h
  · let H := ABPTV.negatePairForm G
    refine ⟨H,?_,Or.inr rfl,H.positive_type_of_vector pts τ hm u hu (neg_pos.mpr h)⟩
    exact ⟨fun v hv ↦ hG.1 v (fun w ↦ neg_eq_zero.mp (show -G.toForm v w = 0 from hv w)),
      fun w hw ↦ hG.2 w (fun v ↦ neg_eq_zero.mp (show -G.toForm v w = 0 from hw v))⟩
  exact ⟨G,hG,Or.inl rfl,G.positive_type_of_vector pts τ hm u hu h⟩

end Representations.InvariantHermitianForm
end ClassicalFPP
