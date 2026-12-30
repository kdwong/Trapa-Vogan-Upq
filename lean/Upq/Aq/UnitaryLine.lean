import AlgebraicFPP.Symplectic.ReversedEntries
import Upq.ConnectedForm
import Upq.Aq.Section
import AlgebraicFPP.ConnectedRealSubpair
import Upq.Units

/-! # The real form of the compact Levi -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open scoped ComplexConjugate
attribute [local instance] AlgHom.convGroup
namespace Parabolic
variable (P : Parabolic G J)
local notation "γ" => G.context.conjugation

/-! ## Conjugation on the Levi pair -/

theorem levi_real (x : P.levi) : (γ).lie x.val ∈ P.levi := by
  rw [P.levi_entries]
  exact fun i j hij ↦ G.coords.real_zero ((P.levi_entries x.val).mp x.property j i (Ne.symm hij))

def conjugation : PairConjugation P.pair := by
  letI := finiteTangent P.pair
  exact pairCoordinateConjugation G.pair P.pair P.N.compact.coordinate P.levi.incl
    Subtype.val_injective (γ) P.realized.compactReal
    (CompactFactor.fixedRestriction (γ) P.levi (fun x hx ↦ P.levi_real ⟨x,hx⟩))
    (fun _ ↦ rfl) (fun x ↦ (CoordinateConjugation.quotient_apply _ _ _ _ x).symm)
    P.tangent_inclusion (pairCoordinate_adjoint_of_connected _ _ _ _ P.leviPresentation.separates
      P.realized.connected G.algebraic.adjoint_differential P.leviPresentation.adjoint_differential
      P.tangent_inclusion)

theorem traces_real (x : P.levi) :
    P.layout.traces (G.coords.lie (P.conjugation.lie x).val) =
      -conj (P.layout.traces (G.coords.lie x.val)) := by
  change P.layout.traces (G.coords.lie ((γ).lie x.val)) = _
  rw [Layout.traces,Layout.traces,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [G.coords.real_entry,UnitaryMatrixCoordinates.BlockInductionCoordinates.signature_diagonal,
    Matrix.diagonal_apply_eq,mul_right_comm,← UnitaryMatrixCoordinates.rowSign,
    UnitaryMatrixCoordinates.rowSign_square,one_mul,map_mul,map_intCast,mul_neg]

/-! ## A positive definite invariant form on the inducing character -/

theorem unitary {Z : Representations.{0} P.pair} (hz : P.character Z) :
    Z.IsUnitarizable P.conjugation := by
  let := FiniteDimensional.of_finrank_eq_succ hz.1
  let e : Z.V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq Z.V ℂ (hz.1.trans (Module.finrank_self ℂ).symm)
  let F : Z.V →ₗ⋆[ℂ] Z.V →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ conj (e v) • e.toLinearMap
      map_add' := by intro x y; rw [map_add,map_add,add_smul]
      map_smul' := by intro z v; rw [map_smul,smul_eq_mul,map_mul,mul_smul] }
  have he (v w : Z.V) : F v w = conj (e v) * e w := rfl
  refine ⟨(show ConnectedPair P.pair from P.realized.connected).form P.conjugation Z
    F ⟨?_⟩ ?_,?_⟩
  · intro v w
    rw [he,he,map_mul,starRingEnd_self_apply,mul_comm]
  · intro x v w
    rw [hz.2.1,hz.2.1,P.traces_real,neg_smul,neg_neg,map_smulₛₗ,LinearMap.smul_apply,map_smul]
  intro v hv
  change 0 < (F v v).re
  rw [he,mul_comm,Complex.mul_conj,Complex.ofReal_re]
  exact Complex.normSq_pos.mpr ((map_ne_zero_iff e e.injective).mpr hv)

end Parabolic
end Upq.Aq

end
