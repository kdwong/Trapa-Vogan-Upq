import Upq.Aq.ProductSpectrum
import Upq.Aq.UpperMultiplicity
import Upq.Aq.Cyclic
import Upq.Aq.WeaklyFair
import Upq.Aq.ExteriorProduct

/-! # Irreducibility and cyclicity of the external product of three factors -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
namespace Relative.ProductCoordinates
variable {p' q' : ℕ} {H : UnitaryPair p' q'} {e : ℤ} {hn : 0 < p+q} {ha : 0 < m+n}
  {P : Parabolic H (frame p q m n e hn ha)} {X : Representations.{0} G.pair}
  {Z : Representations.{0} P.pair} (C : ProductCoordinates X Z)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

include C in
theorem dichotomy (hi : X.IsIrreducible) (S : Submodule ℂ Z.V)
    (hS : ∀ x v, v ∈ S → Z.action x v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  let T := S.comap C.f.toLinearMap
  have ht : ∀ x v, v ∈ T → X.action x v ∈ T := by
    intro x v hv
    obtain ⟨y,hy⟩ := C.middle_surjective (G.coords.lie x)
    have hm := hS y (C.f v) hv
    rw [C.action,show (H.coords.lie y.val).submatrix C.s.idx C.s.idx = G.coords.lie x from hy,
      G.coords.lie.symm_apply_apply] at hm
    exact (S.add_mem_iff_left (S.smul_mem _ (show C.f v ∈ S from hv))).mp hm
  let e := Submodule.orderIsoMapComap C.f
  have h : e.symm S = ⊥ ∨ e.symm S = ⊤ := CompactProduct.stable_dichotomy G hi T ht
  simpa using h.imp (congrArg e) (congrArg e)

include C in
theorem irreducible (hi : X.IsIrreducible) : Z.IsIrreducible := by
  let := Z.coaction
  let := hi.1
  refine ⟨C.f.injective.nontrivial,fun S h ↦ ?_⟩
  exact (C.dichotomy hi S.toSubmodule h).imp
    TauCeti.Subcomodule.toSubmodule_eq_bot.mp TauCeti.Subcomodule.toSubmodule_eq_top.mp

section
/-! ## The external product is a Harish–Chandra module -/

include C in
theorem harishChandra (hc : X.IsHarishChandra) (hi : X.IsIrreducible) :
    Z.IsHarishChandra := by
  exact (Z.isHC_iff_of_simple (C.irreducible hi)).mpr (C.compact_finite hc)
end

section
attribute [local instance] AlgHom.convGroup

/-! ## Restriction to the middle block commutes with both real structures -/

theorem restrict_real (x : P.levi) :
    G.coords.lie.symm ((H.coords.lie (P.conjugation.lie x).val).submatrix C.s.idx C.s.idx) =
      G.context.conjugation.lie
        (G.coords.lie.symm ((H.coords.lie x.val).submatrix C.s.idx C.s.idx)) := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie (G.coords.lie.symm ((H.coords.lie
    (H.context.conjugation.lie x.val)).submatrix C.s.idx C.s.idx)) = G.coords.lie _
  rw [G.coords.lie.apply_symm_apply]
  ext i j
  simp only [Matrix.submatrix_apply,H.coords.real_entry,G.coords.real_entry,G.coords.lie.apply_symm_apply,
    CompactFactor.signature_diagonal,Matrix.diagonal_apply_eq,Rows.row_eq,C.s.rows]

section
/-! ## Unitarity of the product with the two exterior determinant characters -/

open scoped ComplexConjugate

def inducedForm (F : X.InvariantHermitianForm G.context.conjugation) :
    Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ :=
  (F.toForm.comp C.f.symm.toLinearMap).compl₂ C.f.symm.toLinearMap

theorem inducedForm_apply (F : X.InvariantHermitianForm G.context.conjugation) (v w : X.V) :
    C.inducedForm F (C.f v) (C.f w) = F.toForm v w := by
  change F.toForm (C.f.symm (C.f v)) (C.f.symm (C.f w)) = _
  rw [C.f.symm_apply_apply,C.f.symm_apply_apply]

theorem invariant_lie (F : X.InvariantHermitianForm G.context.conjugation)
    (x : P.levi) (v w : Z.V) :
    C.inducedForm F (Z.action x v) w = C.inducedForm F v (-(Z.action (P.conjugation.lie x) w)) := by
  obtain ⟨v,rfl⟩ := C.f.surjective v
  obtain ⟨w,rfl⟩ := C.f.surjective w
  rw [C.action,C.action,P.traces_real,C.restrict_real,map_add,LinearMap.add_apply,
    map_smulₛₗ,LinearMap.smul_apply,neg_add,neg_smul,neg_neg]
  simp only [map_add,map_smul,map_neg,C.inducedForm_apply,F.lieInvariant]

include C in
theorem unitary
    (h : X.IsUnitarizable G.context.conjugation) : Z.IsUnitarizable P.conjugation := by
  obtain ⟨F,hF⟩ := h
  refine ⟨(show ConnectedPair P.pair from P.realized.connected).form P.conjugation Z
    (C.inducedForm F) ⟨fun v w ↦ F.hermitian.eq (C.f.symm v) (C.f.symm w)⟩
    (C.invariant_lie F),?_⟩
  intro v hv
  exact hF (C.f.symm v) ((map_ne_zero_iff _ C.f.symm.injective).mpr hv)

theorem product_unitary (hp : Product e hn ha G H P X Z)
    (h : X.IsUnitarizable G.context.conjugation) : Z.IsUnitarizable P.conjugation := by
  obtain ⟨s,f,hf,_⟩ := hp
  exact (ProductCoordinates.mk f s hf).unitary h
end
end

end Relative.ProductCoordinates
end Upq.Aq

end
