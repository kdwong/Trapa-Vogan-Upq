import Upq.RootOrder
import Upq.Unpaired
import Upq.SegmentChoice

/-! # The compact spectrum in the real parabolic construction

We use Wong and Zhang, IMRN 2024, §2.2, Method II (pp. 10682–10683),
compact Frobenius reciprocity, the highest weight theorem and the
Hecht–Schmid Blattner formula. The external input below is the support
part of these results. No inequality for an initial union is assumed. -/

noncomputable section
open Finset ClassicalFPP
namespace Upq

namespace Blocks
variable {p q : ℕ} (d : UnitaryBlockDatum p q)

/-- Positive noncompact roots of the remaining discrete series, in the
order determined by its Harish–Chandra parameter. -/
def discreteRoot (i j : Fin d.length) : Prop :=
  j < i ∧ color d i * color d j = -1

/-- A nonzero term of Blattner's formula. The weights of the discrete
series are indexed by the unpaired positions, extended by zero. -/
def BlattnerTerm (ν : Fin d.length → ℝ) : Prop :=
  (∀ i, color d i = 0 → ν i = 0) ∧
  (∀ i j, color d i = color d j → j < i →
    ν j + compactHalf d j ≤ ν i + compactHalf d i) ∧
  ∃ w : Equiv.Perm (Fin d.length), (∀ i, color d (w i) = color d i) ∧
    RootOrder (discreteRoot d) (fun i ↦ ν (w i) + compactHalf d (w i))
      (fun i ↦ discreteBase d i + compactHalf d i)

/-- Positions of the paired circles and the possible single unpaired
coordinate of a block. -/
abbrev Positions (i : Fin d.length) :=
  (Fin (min (d.block i).topSize (d.block i).bottomSize) × Bool) ⊕
    Fin (if color d i = 0 then 0 else 1)

abbrev Fiber (i : Fin d.length) :=
  ↥(univ.filter fun j ↦ label d j = i)

/-- Restriction of a torus weight to the compact Levi. Each circle
receives one upper and one lower entry and has weight 2g. -/
def CircleRestriction (ω : Index p q → ℝ) (ν : Fin d.length → ℝ) : Prop :=
  ∀ i, ∃ e : Positions d i ≃ Fiber d i,
    (∀ j, ω (e (.inl (j, true))).val + ω (e (.inl (j, false))).val =
      2 * (d.block i).content) ∧ (∀ t, ω (e (.inr t)).val = ν i)

theorem restriction_sum (ω : Index p q → ℝ) (ν : Fin d.length → ℝ)
    (hb : BlattnerTerm d ν) (hr : CircleRestriction d ω ν) (i : Fin d.length) :
    blockSum d ω i = angular d i + ν i := by
  obtain ⟨e, hp, hu⟩ := hr i
  have h : blockSum d ω i = ∑ j : Positions d i, ω (e j).val :=
    (sum_finset_coe ω (univ.filter fun j ↦ label d j = i)).symm.trans
      (Equiv.sum_comp e (fun j ↦ ω j.val)).symm
  rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hp, hu, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, angular, pairs]
  by_cases hi : color d i = 0
  · simp [hi, hb.1 i hi]
  · simp [hi]

/-- A highest vector for the compact Levi has a nonzero torus component
of weight ω. Its restriction to each paired circle is the angular
character. Adding on a block gives the third condition. -/
def LeviWeight (μ : UnitaryWeight p q) : Prop :=
  ∃ (ω : Index p q → ℝ) (ν : Fin d.length → ℝ),
    RootOrder Precedes (Upq.entry μ) ω ∧ BlattnerTerm d ν ∧
    ∀ i, blockSum d ω i = angular d i + ν i

theorem discrete_sum_le {ν : Fin d.length → ℝ} (h : BlattnerTerm d ν) (k : ℕ) :
    ∑ i ∈ above (id : Fin d.length → Fin d.length) k, discreteBase d i ≤
      ∑ i ∈ above (id : Fin d.length → Fin d.length) k, ν i := by
  obtain ⟨_, hdom, w, hw, hr⟩ := h
  let S := above (id : Fin d.length → Fin d.length) k
  have h₁ := hr.sum_le S (by
    intro i j hij hj
    exact mem_above.mpr ((mem_above.mp hj).trans hij.1))
  have h₂ := dominant_perm_sum_le (color d) S (fun i ↦ ν i + compactHalf d i) w hw (by
    intro i j hc hi hj
    have hi' : k < i.val := mem_above.mp hi
    have hj' : ¬ k < j.val := fun h ↦ hj (mem_above.mpr h)
    exact hdom i j hc (by omega))
  have h₃ := h₁.trans h₂
  rw [sum_add_distrib, sum_add_distrib] at h₃
  exact le_of_add_le_add_right h₃

theorem compact_sum_le (hd : d.IsValid) {μ : UnitaryWeight p q} {ω : Index p q → ℝ}
    (h : RootOrder Precedes (Upq.entry μ) ω) (k : ℕ) :
    ∑ j ∈ above (label d) k, ω j ≤ sumOn μ (above (label d) k) := by
  apply h.sum_le
  intro i j hij hj
  apply mem_above.mpr
  apply lt_of_lt_of_le (mem_above.mp hj)
  rcases i with i | i <;> rcases j with j | j
  · exact hd.2.2.2.2.1 hij
  · exact False.elim hij
  · exact False.elim hij
  · exact hd.2.2.2.2.2.1 hij

/-- The first inequality of Lemma 2.2 for the weight of the induction. -/
theorem dominates_of_levi (hd : d.IsValid) (μ : UnitaryWeight p q)
    (h : LeviWeight d μ) : Dominates d μ := by
  obtain ⟨ω, ν, hw, hb, he⟩ := h
  intro k
  apply le_trans _ (compact_sum_le d hd hw k)
  unfold sumOn
  rw [sum_above, sum_above]
  simp_rw [block_decomposition d hd, he]
  rw [sum_add_distrib, sum_add_distrib]
  exact add_le_add_right (discrete_sum_le d hb k) _

end Blocks

namespace External
open Blocks

/-- External support formulas for a real parabolic standard module.

Wong–Zhang, Theorem 2.3 and §2.2 Method II, give a datum, an occurring
lowest type of that datum and the real parabolic representation having X
as a subquotient. On restriction to K the compact picture and Frobenius
reciprocity give a Levi summand. The highest weight theorem gives the
positive compact root expansion of μ−ω. Hecht–Schmid [HS75] supplies a
Weyl permutation and a partition into positive noncompact roots of the
discrete series. This assertion only asks for the existence of one
nonzero term, with no multiplicity or sign conclusion. -/
axiom realParabolicSupport (D : Datum) :
    ∃ (d : UnitaryBlockDatum D.p D.q) (hd : d.IsValid),
      D.G.Occurs D.X (base d hd) ∧
      ∀ μ : D.Weight, D.G.Occurs D.X μ →
        ∃ (ω : Index D.p D.q → ℝ) (ν : Fin d.length → ℝ),
          RootOrder Precedes (Upq.entry μ.val) ω ∧ BlattnerTerm d ν ∧
          CircleRestriction d ω ν

end External

namespace Datum
open Blocks

/-- Lemma 2.2 for the specified lowest type, including singular characters. -/
theorem block_inequalities (D : Datum) :
    ∃ (d : UnitaryBlockDatum D.p D.q), d.IsValid ∧ Equality d D.τ.val ∧
      ∀ k : ℕ, D.Cut (above (label d) k) := by
  obtain ⟨d, hd, ho, h⟩ := External.realParabolicSupport D
  refine ⟨d, hd, transfer_to_specified D d hd ho ?_⟩
  intro μ hμ
  obtain ⟨ω,ν,hw,hb,hr⟩ := h μ hμ
  exact dominates_of_levi d hd μ.val ⟨ω,ν,hw,hb,restriction_sum d ω ν hb hr⟩

/-- The partial sum cut with comparison (6) at the first drop. -/
theorem segment_choice : SegmentChoice := by
  intro D
  obtain ⟨d, hd, he, hc⟩ := D.block_inequalities
  exact segment_of_equality D d hd he hc

theorem reduce_of_lift (lift : LiftNegative) (D : Datum) (μ : D.Weight) (bad : D.Bad μ) :
    Reduced := reduction_from_lifts segment_choice lift D μ bad

end Datum
end Upq
