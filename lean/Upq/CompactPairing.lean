import ClassicalFPP.ProductRationalIsotypic
import Upq.GeneralCompact
import Upq.CompactNegative
import Upq.FiniteFamily

/-! # Orthogonality and highest vector tests before taking the quotient -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule Matrix
namespace Upq.UnitaryPair
open Upq.Compact
variable {p q : ℕ} (G : UnitaryPair p q) (T : Representations.{0} G.pair)
set_option maxHeartbeats 750000
attribute [local instance 100] LieRing.ofAssociativeRing

variable (hc : T.IsHarishChandra)
include hc

/-- Orthogonality of two distinct highest weights, using the rational
compact form theorem of ClassicalFPP. -/
theorem orthogonal (H : G.Form T) {μ ν : Dominant p q} (hne : μ ≠ ν)
    {x y : T.V} (hx : x ∈ isotype (G.units T) μ) (hy : y ∈ isotype (G.units T) ν) :
    H.toForm x y = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  let σ := G.rep μ
  let τ := G.rep ν
  let : IsEmpty (Representation.Equiv (pointRepresentation σ.action)
      (pointRepresentation τ.action)) := by
    refine ⟨fun e ↦ ?_⟩
    have he : G.space T ν = G.space T μ := G.point_isotypic_eq T (σ := σ) (τ := τ)
      (Representation.Equiv.mk e.toLinearEquiv fun k ↦ e.isIntertwining' (G.points k))
    rw [G.space_eq T hc, G.space_eq T hc] at he
    have hx' : x ∈ isotype (G.units T) ν := he.symm ▸ hx
    exact hx0 (((G.resolution T hc).fixed μ x hx).symm.trans ((G.resolution T hc).other μ ν hne x hx'))
  rw [← G.space_eq T hc] at hx hy
  exact CompactType.isotypic_orthogonal_of_compactPoints σ τ T.coaction G.points
    G.separate G.continuous H.toForm (G.real_invariant T H) x y hx hy

omit hc in
/-- A real compact invariant subspace is stable under each compact matrix
unit. The real points separate the coordinate algebra, so the subspace is
a rational subcomodule and its inclusion commutes with differentiation. -/
theorem stable_of_points (S : Submodule ℂ T.V)
    (hs : ∀ k v, v ∈ S → atPoint (G.points k).ofConv T.coaction v ∈ S) :
    Stable (G.units T) S := by
  let := T.coaction
  let W := subcomoduleOfSeparatingPoints _ G.separate T.coaction S hs
  intro i j hij v hv
  obtain ⟨D, hD⟩ := G.compact_unit i j hij
  rw [G.units_tangent T hD,T.differential]
  exact W.rid_lTensor_coact_mem (tangentFunctional _ D) hv

/-- A negative square in a full isotypic space is witnessed on a nonzero
compact submodule on which the form is negative definite. -/
theorem negative_subspace (H : G.Form T) {μ : Dominant p q} (h : G.NegativeAt T H μ) :
    ∃ N : Submodule ℂ T.V, Pure (G.units T) μ N ∧ N ≠ ⊥ ∧
      ∀ v ∈ N, v ≠ 0 → (H.toForm v v).re < 0 := by
  let := T.coaction
  let S := (G.rep μ).isotypicComodule T.coaction
  have he : S.toSubmodule = G.space T μ := (G.rep μ).isotypicComodule_toSubmodule _
  let : FiniteDimensional ℂ S := show FiniteDimensional ℂ S.toSubmodule from
    he.symm ▸ G.finite_space T hc μ
  obtain ⟨B,hb,hB,hpos⟩ := exists_positive_invariant_form_of_compactPoints
    G.points G.continuous S.instComodule
  let ρ := (pointRepresentation S.instComodule).comp G.points
  let b := H.toForm.domRestrict₁₂ S.toSubmodule S.toSubmodule
  have heq (k : G.K) (v : S) : (ρ k v : S).val = atPoint (G.points k).ofConv T.coaction v :=
    (atPoint_natural (G.points k).ofConv S.toSubmodule.subtype S.subtype.map_coact v).symm
  have hi (k : G.K) (v w : S) : b (ρ k v) (ρ k w) = b v w := by
    change H.toForm (ρ k v).val (ρ k w).val = H.toForm v w
    rw [heq,heq]
    exact G.real_invariant T H k v w
  obtain ⟨x,hx,hneg⟩ := h
  obtain ⟨N,hn,hs,hN⟩ := negative_eigenspace ρ B b hb
    (H.hermitian.domRestrict _) hpos hB hi ⟨x,show x ∈ S.toSubmodule from he.symm ▸ hx⟩ hneg
  refine ⟨N.map S.toSubmodule.subtype, ⟨G.stable_of_points T _ ?_, ?_⟩, ?_, ?_⟩
  · rintro k _ ⟨v,hv,rfl⟩
    exact ⟨ρ k v,hs k v hv,heq k v⟩
  · rw [← G.space_eq T hc, ← he]
    exact Submodule.map_subtype_le _ _
  · intro hz
    apply hn
    exact bot_unique fun v hv ↦ (show v = 0 from Subtype.ext (show v.val ∈ (⊥ : Submodule ℂ T.V) from
      hz ▸ (show v.val ∈ N.map S.toSubmodule.subtype from ⟨v,hv,rfl⟩)))
  · rintro _ ⟨v,hv,rfl⟩ h0
    exact hN v hv fun hz ↦ h0 (congrArg Subtype.val hz)

theorem nonnegative_of_highest (H : G.Form T) (μ : Dominant p q)
    (h : ∀ v ∈ G.hw T μ, 0 ≤ (H.toForm v v).re) : G.NonnegativeAt T H μ := by
  intro v hv
  by_contra! hneg
  obtain ⟨N,⟨hs,hn⟩,hne,hN⟩ := G.negative_subspace T hc H (μ := μ) ⟨v,hv,hneg⟩
  obtain ⟨x,hx,hw,hx0⟩ := (G.resolution T hc).highest_in μ N hs hn hne
  exact (hN x hx hx0).not_ge (h x hw)

end Upq.UnitaryPair
