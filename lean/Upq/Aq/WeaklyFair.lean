import Upq.Aq.LineEntries
import Upq.Aq.BlockRho
import Upq.Aq.Statement
import Upq.Aq.UnitaryLine

/-! # Weak dominance on the center of the Levi -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

section
open Finset

theorem Layout.block_surjective (d : Layout J p q) : Function.Surjective d.block := by
  intro k
  have h : 0 < (univ.filter (fun i ↦ d.block i = k)).card := by
    rw [d.block_count]
    exact J[k].pos
  obtain ⟨i,_,hi⟩ := filter_nonempty_iff.mp (card_pos.mp h)
  exact ⟨i,hi⟩

namespace Parabolic
variable (P : Parabolic G J)
local notation "𝓘" => Fin (p+q)

/-- Half the sum of the roots eᵢ − eⱼ in the nilradical, in diagonal coordinates. -/
def rhoU (i : 𝓘) : ℝ :=
  (((univ.filter (fun j ↦ P.layout.block i < P.layout.block j)).card : ℝ) -
    (univ.filter (fun j ↦ P.layout.block j < P.layout.block i)).card) / 2

/-- The differential of the inducing line shifted by the half sum. -/
def lambdaRho (i : 𝓘) : ℝ := (exponent J (P.layout.block i) : ℝ) + P.rhoU i

/-- The root inequalities for the shifted character, constant on each Levi block. -/
def WeaklyFair : Prop := ∀ a : P.roots, 0 ≤ P.lambdaRho a.val.1 - P.lambdaRho a.val.2

theorem rhoU_twice (i : 𝓘) : 2 * P.rhoU i = (detWeight J (P.layout.block i) : ℝ) := by
  rw [rhoU,P.layout.later,P.layout.earlier,detWeight,Int.cast_sub,Int.cast_natCast,
    Int.cast_natCast]
  ring

theorem lambdaRho_eq (i : 𝓘) :
    2 * P.lambdaRho i = (J[P.layout.block i].center : ℝ) + 1 - ((p+q:ℕ):ℝ) := by
  have h := restored_center J (P.layout.block i)
  rw [P.layout.rank_total] at h
  rw [lambdaRho,mul_add,P.rhoU_twice,detWeight]
  push_cast
  have hh := congrArg (Int.cast (R := ℝ)) h
  push_cast at hh
  linarith

theorem central_weight {i j} (h : P.layout.block i = P.layout.block j) :
    P.lambdaRho i = P.lambdaRho j := by
  simp only [lambdaRho,rhoU,h]

theorem dominance_iff : P.WeaklyFair ↔ Fair J := by
  rw [Fair,List.pairwise_iff_get]
  have h (i j : 𝓘) : 0 ≤ P.lambdaRho i - P.lambdaRho j ↔
      J[P.layout.block j].center ≤ J[P.layout.block i].center := by
    rw [sub_nonneg,← mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num),
      P.lambdaRho_eq,P.lambdaRho_eq,sub_le_sub_iff_right,add_le_add_iff_right,Int.cast_le]
  constructor
  · intro hf i j hij
    obtain ⟨i,rfl⟩ := P.layout.block_surjective i
    obtain ⟨j,rfl⟩ := P.layout.block_surjective j
    exact (h i j).mp (hf ⟨(i,j),hij⟩)
  intro hf a
  exact (h a.val.1 a.val.2).mpr (hf _ _ a.property)

/-- Evaluation on the Levi is the character differential plus one half
of the trace of the adjoint action on the actual nilradical. -/
theorem shifted_trace (x : P.levi) :
    ∑ i, (P.lambdaRho i : ℂ) * G.coords.lie x.val i i =
      P.layout.traces (G.coords.lie x.val) + P.N.determinant.differential (P.into x) / 2 := by
  rw [P.determinant,Layout.traces,Finset.sum_div,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := congrArg (Complex.ofReal) (P.rhoU_twice i)
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast] at h
  change (P.lambdaRho i : ℂ) * G.coords.lie x.val i i =
    _ + (detWeight J (P.layout.block i) : ℂ) * G.coords.lie x.val i i / 2
  rw [lambdaRho,Complex.ofReal_add,Complex.ofReal_intCast,← h]
  ring

end Parabolic
end

section
/-! ## The hypotheses of weakly fair unitarity -/

open CategoryTheory

namespace Parabolic
variable (P : Parabolic G J)

def ThetaStable : Prop :=
  ∀ x ∈ P.N.parabolic, G.coords.lie.symm (unitarySignatureMatrix p q *
    G.coords.lie x * unitarySignatureMatrix p q) ∈ P.N.parabolic

theorem theta_stable : P.ThetaStable := by
  intro x hx
  rw [P.parabolic_entries,LieEquiv.apply_symm_apply,CompactFactor.signature_diagonal]
  intro i j hij
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,(P.parabolic_entries _).mp hx i j hij,
    mul_zero,zero_mul]

theorem opposite_real (x : G.g) :
    G.context.conjugation.lie x ∈ P.opposite ↔ x ∈ P.N.radicalEmbedding.range := by
  rw [P.opposite_iff,P.radical_iff]
  exact ⟨fun a i j hij ↦ (G.coords.real_zero_iff x j i).mp (a j i hij),
    fun a i j hij ↦ G.coords.real_zero (a j i hij)⟩

end Parabolic

variable {X : Representations.{0} G.pair}

namespace External

/-- Knapp–Vogan, Definition 0.52 and Theorems 0.53(b), 0.54, weakly fair unitarity for one-dimensional
coefficients. The normalized right functor includes the determinant
of the nilradical. -/
axiom weaklyFair (P : Parabolic G J) (Z : Representations.{0} P.pair)
    (ht : P.ThetaStable) (hz : P.character Z) (hu : Z.IsUnitarizable P.conjugation)
    (hf : P.WeaklyFair) :
    ((P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z).IsUnitarizable
      G.context.conjugation

end External

theorem Presentation.unitary (h : Presentation G X) :
    X.IsUnitarizable G.context.conjugation := by
  obtain ⟨_,J,_,hf,P,Z,hz,⟨e⟩⟩ := h
  exact (Representations.isUnitarizable_iff_of_iso G.context.conjugation e).mpr
    (External.weaklyFair P Z P.theta_stable hz (P.unitary hz) (P.dominance_iff.mpr hf))

theorem presentation_iff (h : Nontrivial X.V) :
    Presentation G X ↔
      ∃ J : Columns, Signature J p q ∧
        ∃ (P : Parabolic G J) (Z : Representations.{0} P.pair),
          P.ThetaStable ∧ P.character Z ∧ Z.IsUnitarizable P.conjugation ∧
          P.WeaklyFair ∧ Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z) := by
  constructor
  · rintro ⟨_,J,hs,hf,P,Z,hz,he⟩
    exact ⟨J,hs,P,Z,P.theta_stable,hz,P.unitary hz,P.dominance_iff.mpr hf,he⟩
  rintro ⟨J,hs,P,Z,_,hz,_,hf,he⟩
  exact ⟨h,J,hs,P.dominance_iff.mp hf,P,Z,hz,he⟩
end

end Upq.Aq

end
