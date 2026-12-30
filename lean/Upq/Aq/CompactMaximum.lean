import AlgebraicFPP.UnitaryLowestGrade
import Upq.Aq.ScalarCoordinate
import Upq.Aq.ExteriorSpectrum
import Upq.Aq.CompactCochain
import Upq.Central

/-! # A central bound independent of the cohomological degree -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

attribute [local instance] AlgHom.convGroup
local notation "𝓘" => Fin (p+q)

namespace Parabolic
open Rows
variable (P : Parabolic G J)

open LieCochain
variable (z : ℕ → ℤ)

def delta (a : P.roots) : ℂ := P.weights z a.val.2 - P.weights z a.val.1

theorem delta_le (hz : Antitone z) (a : P.roots) : (P.delta z a).re ≤ 0 := by
  simp only [delta,weights,Complex.sub_re,Complex.intCast_re,sub_nonpos]
  exact_mod_cast hz (show (P.layout.block a.val.1).val ≤ (P.layout.block a.val.2).val
    from a.property.le)

theorem delta_action (a : P.roots) :
    ⁅(P.centralUpper z).val,(P.oppositeBasis a).val⁆ =
       P.delta z a • (P.oppositeBasis a).val := by
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie ⁅_,_⁆ = G.coords.lie (_ • _)
  rw [G.coords.lie.map_lie,map_smul,P.central_matrix,P.oppositeBasis_eq,
    Langlands.RealCoveringGroups.matrixDiagonal_lie_single]
  rfl

def chargeWeight := P.layout.traces (Matrix.diagonal (P.weights z))

variable {Z : Representations.{0} P.pair}

theorem inflated_weight (hZ : P.character Z)
    (v : Z.V) :
    (P.N.normalizedInflationFunctor.obj Z).action (P.centralUpper z) v =
      (P.chargeWeight z + P.totalShift z) • v := by
  change P.normalized Z (P.centralLevi z) v = _
  rw [P.normalized_apply,hZ.2.1,add_smul]
  change P.layout.traces (G.coords.lie (P.centralUpper z).val) • v + _ = _
  rw [P.central_matrix]
  rfl

theorem bound_below (hz : Antitone z) (hZ : P.character Z)
    (w : ℂ) (v : (P.N.normalizedCoinductionFunctor.obj Z).V)
    (hv : (P.N.normalizedCoinductionFunctor.obj Z).action (P.centralUpper z).val v = w • v) (hn : v ≠ 0) :
    (P.chargeWeight z).re + (P.totalShift z).re ≤ w.re := by
  obtain ⟨a,ha,_⟩ := coinduced_weight P.N.parabolic (P.N.normalizedInflationFunctor.obj Z)
    P.N.ambient_bracket P.isCompl.symm P.oppositeBasis (P.delta z) (P.centralUpper z)
    (P.delta_action z) _ (P.inflated_weight z hZ) w v hv hn
  rw [ha,Complex.sub_re,Complex.add_re]
  linarith [weight_sum_nonpos (d := P.delta z) (P.delta_le z hz) a]

set_option maxHeartbeats 650000 in
theorem necessary (hz : Antitone z) (hZ : P.character Z)
    {W : Representations.{0} (Rows.pair G)} {n : ℕ}
    (h : CompactRelative.Admits P.compactAtLevi P.compactLevi
      (Representations.restrictCompact P.compactRestriction W) (P.N.stage.restrictAmbientToCompact.obj (P.N.normalizedCoinductionFunctor.obj Z)) n)
    {b : ℝ} (hb : GradeBound (W.action (P.central z).val) b) :
    (P.chargeWeight z).re ≤ b := by
  obtain ⟨f,hf,he⟩ := h
  have ht := ExteriorWeight.tensor (P.exterior_bound z hz n) hb f hf (he (P.central z))
    _ (P.bound_below z hz hZ)
  rwa [add_comm (P.totalShift z).re,add_le_add_iff_right] at ht

end Parabolic

namespace Rows
variable (G : UnitaryPair p q)
variable {G} {μ : Dominant p q} {W : Representations.{0} (pair G)}

section
/-! ## A cyclic highest-weight vector for the compact restriction -/

open CompactProduct

/-- All entries on a row are ordered by decreasing real part. -/
def Ordered (t : 𝓘 → ℂ) : Prop :=
  Antitone (fun a ↦ (t (first q a)).re) ∧ Antitone (fun b ↦ (t (second p b)).re)

theorem raising {m : ℕ} (row : Fin m → 𝓘) (t : 𝓘 → ℂ)
    (ht : Antitone fun a ↦ (t (row a)).re) (i j)
    (h : 0 < (t i - t j).re) (a b : Fin m) (hab : ¬ a < b) :
    G.coords.lie (unit G i j).val (row a) (row b) = 0 := by
  rw [unit_single,Matrix.single_apply,if_neg]
  rintro ⟨rfl,rfl⟩
  exact h.not_ge (sub_nonpos.mpr (ht (le_of_not_gt hab)))

end

/-! ## The highest weight gives the maximum on an ordered diagonal -/

theorem Realizes.ordered (h : Realizes G (G.rep μ) W) (t : 𝓘 → ℂ)
    (ht : Ordered (p := p) (q := q) t) :
    GradeBound (W.action (diag G t)) (highestWeight μ t).re := by
  obtain ⟨L,hs,hL⟩ := h
  obtain ⟨v,hv,hdiag,hraise⟩ := G.coords.compact_highest G.highest μ.1 μ.2
  apply GradeBound.of_generators W.action (diag G t) _ (L v)
  · obtain ⟨D,hD⟩ := full G (diag G t)
    have hd : G.coords.lie (G.pair.inclusion D) = Matrix.diagonal t :=
      (congrArg (fun x : compactLie G ↦ G.coords.lie x.val) hD).trans (diag_matrix G t)
    have he := hdiag D
    simp only [hd,Matrix.diagonal_apply_eq,Complex.ofReal_zero,sub_zero] at he
    rw [← hD,hL,he (by intro a b h; simp [h]) (by intro a b h; simp [h]),map_smul]
    rfl
  · intro S hS hs' x
    obtain ⟨w,rfl⟩ := hs x
    refine G.coords.compact_generates (G.rep μ) v hv (S.comap L) hS ?_ w
    intro D y hy
    have he := hs' ((pair G).inclusion D) (L y) hy
    rw [hL] at he
    exact he
  intro N hN x
  apply UnitarySection.mem_of_matrix_units
    (G.coords.lie.toLieHom.comp (compactLie G).incl)
    (G.coords.lie.injective.comp Subtype.val_injective) N x
  intro i j h
  have hr : i.val < p ↔ j.val < p := Classical.byContradiction fun e ↦
    h ((compact_iff G _).mp x.property i j e)
  refine ⟨unit G i j,hN _ ?_,(unit_single G i j).trans (by rw [if_pos hr])⟩
  rcases le_or_gt (t i - t j).re 0 with hij|hij
  · exact .inl ⟨_,hij,unit_weight G t i j⟩
  refine .inr ⟨0,?_⟩
  obtain ⟨D,hD⟩ := full G (unit G i j)
  have he := hraise D
  simp only [show G.pair.inclusion D = (unit G i j).val from congrArg Subtype.val hD] at he
  rw [← hD,hL,he (raising (first q) t ht.1 i j hij) (raising (second p) t ht.2 i j hij),map_zero,zero_smul]

end Rows
end Upq.Aq

end
