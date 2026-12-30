import Upq.Aq.BlockRepresentation
import SharedGK.CharacterTwists.InverseCharacter
import ClassicalFPP.SectionFourOriginalCommonTwist
import ClassicalFPP.PairCharacterLine
import ClassicalFPP.SectionFourCharacterTwistForms

/-! # Determinants to arbitrary integral powers -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

namespace DetPower
variable {B g : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g}

theorem inverse_value (χ : PairCharacter P) (b : B →ₐ[ℂ] ℂ) :
    b ((inversePairCharacter χ).value : B) = (b (χ.value : B))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul]
  exact (congrArg b χ.value.isGroupLikeElem_val.mul_antipode_cancel).trans (map_one b)

section
variable {κ : Type} (s : Finset κ) (f : κ → PairCharacter P)

theorem product_value (b : B →ₐ[ℂ] ℂ) :
    b ((finitePairCharacterProduct s f).value : B) = ∏ i ∈ s, b ((f i).value : B) := by
  change b (GroupLike.valMonoidHom ℂ B (∏ i ∈ s, (f i).value)) = _
  rw [map_prod,map_prod]
  rfl

theorem product_differential (x : g) :
    (finitePairCharacterProduct s f).differential x = ∑ i ∈ s, (f i).differential x :=
  LinearMap.sum_apply _ _ _

end

variable [P.Presentation] (X : Representations.{0} P) [FiniteDimensional ℂ X.V]

def character : ℤ → PairCharacter P
  | .ofNat t => pairDeterminantCharacter X t
  | .negSucc t => inversePairCharacter (pairDeterminantCharacter X (t+1))

theorem differential (z : ℤ) (x : g) :
    (character X z).differential x = (z:ℂ) * LinearMap.trace ℂ X.V (X.action x) := by
  cases z with
  | ofNat t =>
    rw [Int.ofNat_eq_natCast,Int.cast_natCast]
    rfl
  | negSucc t =>
    rw [Int.cast_negSucc,neg_mul]
    rfl

theorem natural_value (t : ℕ) (b : B →ₐ[ℂ] ℂ) :
    b ((pairDeterminantCharacter X t).value : B) = (atPoint b X.coaction).det ^ t := by
  have hc : b (pairDeterminantCoefficient X) = (atPoint b X.coaction).det :=
    letI := X.coaction
    (det_atPoint b X.coaction).symm
  change b (pairDeterminantCoefficient X ^ t) = _
  rw [map_pow,hc]

theorem value (z : ℤ) (b : B →ₐ[ℂ] ℂ) :
    b ((character X z).value : B) = (atPoint b X.coaction).det ^ z := by
  cases z with
  | ofNat t =>
    rw [character,Int.ofNat_eq_natCast,zpow_natCast]
    exact natural_value X t b
  | negSucc t =>
    rw [character,inverse_value,zpow_negSucc,natural_value]

end DetPower


namespace Realized
variable {d : Layout J p q} {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (L : Realized d G B)
attribute [local instance] AlgHom.convGroup
variable (k : Fin J.length)
local notation "𝓘" => d.fiber k
local notation "𝓥" => 𝓘 → ℂ
local notation "𝓜" => Matrix 𝓘 𝓘 ℂ


def charBlock (z : ℤ) : PairCharacter L.levi := DetPower.character (L.blockModule k) z

theorem charBlock_differential (z : ℤ) (x : d.diag G) :
    (L.charBlock k z).differential x = (z:ℂ) * (d.cut k (G.coords.lie x.val)).trace := by
  rw [charBlock,DetPower.differential]
  let β : Module.Basis (d.fiber k) ℂ (L.blockModule k).V := Pi.basisFun ℂ 𝓘
  rw [LinearMap.trace_eq_matrix_trace ℂ β]
  change (z:ℂ) * (LinearMap.toMatrixAlgEquiv' ((L.blockModule k).action x)).trace = _
  rw [L.blockModule_action]

theorem charBlock_point (z : ℤ) (b : B →ₐ[ℂ] ℂ) :
    b ((L.charBlock k z).value : B) = (d.cut k (L.matrix (toConv b))).det ^ z := by
  rw [charBlock,DetPower.value,L.blockModule_coaction]
  let β : Module.Basis (d.fiber k) ℂ (L.blockModule k).V := Pi.basisFun ℂ 𝓘
  rw [← LinearMap.det_toMatrix β]
  change (LinearMap.toMatrixAlgEquiv' (atPoint b (L.blockRep k))).det ^ z = _
  rw [L.block_point]

def char : PairCharacter L.levi :=
  finitePairCharacterProduct Finset.univ fun i ↦ L.charBlock i (exponent J i)

theorem char_differential (x : d.diag G) :
    L.char.differential x = d.traces (G.coords.lie x.val) := by
  rw [char,DetPower.product_differential,Layout.traces,← Fintype.sum_fiberwise d.block]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L.charBlock_differential,Matrix.trace,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [j.property]
  rfl

theorem char_point (b : B →ₐ[ℂ] ℂ) :
    b (L.char.value : B) = d.determinants (L.matrix (toConv b)) := by
  rw [char,DetPower.product_value]
  exact Finset.prod_congr rfl fun i _ ↦ L.charBlock_point i _ b

end Realized

/-! ## The one-dimensional inducing representation -/

namespace Realized
variable {d : Layout J p q} {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (L : Realized d G B)
attribute [local instance] AlgHom.convGroup

open CategoryTheory
abbrev line : Representations.{0} L.levi := L.char.line

theorem line_action (x : d.diag G) (v : ℂ) :
    L.line.action x v = d.traces (G.coords.lie x.val) • v := by
  rw [← L.char_differential]
  exact L.char.line_action x v

theorem line_point (b : B →ₐ[ℂ] ℂ) (v : ℂ) :
    atPoint b L.line.coaction v = d.determinants (L.matrix (toConv b)) • v := by
  rw [← L.char_point]
  exact L.char.line_atPoint b v

theorem character : L.parabolic.character L.line :=
  ⟨Module.finrank_self ℂ, L.line_action, L.line_point⟩

theorem induces :
    Induces G J
      ((L.parabolic.N.rightInductionFunctor G.algebraic.preservesBracket L.parabolic.N.degree).obj L.line) :=
  ⟨L.parabolic,L.line,L.character,⟨Iso.refl _⟩⟩

end Realized

/-- Every ordered signature determines the normalized induction of its
character, without any regularity or nonvanishing assumption. -/
theorem induction_exists (G : UnitaryPair p q) (hs : Signature J p q) :
    ∃ X, Induces G J X := by
  obtain ⟨d⟩ := Layout.of_signature hs
  obtain ⟨_,_,_,⟨L⟩⟩ := d.exists_realized G
  exact ⟨_,L.induces⟩

end Upq.Aq

end
