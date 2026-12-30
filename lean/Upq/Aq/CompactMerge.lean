import Upq.StandardPair
import Upq.Aq.Stages
import Upq.Aq.DeterminantLine
import Upq.Aq.CompactInduced

/-! # Induction of a common character on a compact Levi subgroup -/
noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}


open CategoryTheory Rows

variable {X : Representations.{0} G.pair} {k : ℤ}

theorem Parabolic.compact_iso (P : Parabolic G J) {Z : Representations.{0} P.pair}
    (hk : p = 0 ∨ q = 0) (hs : Signature J p q) (ha : Admissible J)
    (hz : P.character Z) (hi : X.IsIrreducible) [FiniteDimensional ℂ X.V]
    (hv : ∃ v : X.V, v ≠ 0 ∧ ∀ x : P.levi, X.action x.val v =
      P.layout.traces (G.coords.lie x.val) • v)
    (hT : GradeBound (X.action (P.central Parabolic.slope).val.val)
      (P.chargeWeight Parabolic.slope).re) :
    Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z) := by
  refine Parabolic.isomorphic hk hi (fun hn ↦ ?_) (P.occurs_compact hk hz hv hT)
  exact (External.mediocre hs ha ⟨P,Z,hz,⟨Iso.refl _⟩⟩ hn).2

namespace DetPower

theorem compact_iso (P : Parabolic G J) {Z : Representations.{0} P.pair}
    (hk : p = 0 ∨ q = 0) (hs : Signature J p q) (ha : Admissible J)
    (he : ∀ i, exponent J i = k) (hz : P.character Z) :
    Nonempty (line G k ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z) := by
  have h (x : G.g) (v : (line G k).V) :
      (line G k).action x v = P.layout.traces (G.coords.lie x) • v := by
    simp only [line_action,Layout.traces,he,Matrix.trace,Matrix.diag_apply,Finset.mul_sum]
  refine P.compact_iso hk hs ha hz (line_irreducible G k)
    ⟨(1:ℂ),(show (1:ℂ) ≠ 0 from one_ne_zero),fun x ↦ h x.val _⟩ ?_
  intro S hS v
  apply hS (P.chargeWeight Parabolic.slope) le_rfl v
  exact (h _ _).trans (congrArg (fun M ↦ P.layout.traces M • v) (P.central_matrix _))

theorem compact_line (hk : p = 0 ∨ q = 0) (hs : Signature J p q) (ha : Admissible J)
    (he : ∀ i, exponent J i = k) :
    Induces G J X ↔ Nonempty (X ≅ line G k) := by
  constructor
  · rintro ⟨P,Z,hz,⟨e⟩⟩
    obtain ⟨a⟩ := compact_iso P hk hs ha he hz
    exact ⟨e.trans a.symm⟩
  · rintro ⟨e⟩
    obtain ⟨d⟩ := Layout.of_signature hs
    obtain ⟨_,_,_,⟨L⟩⟩ := d.exists_realized G
    obtain ⟨a⟩ := compact_iso L.parabolic hk hs ha he L.character
    exact L.induces.transport (e.trans a)

end DetPower

/-! ## Contraction of a compact block with constant determinant exponent -/

variable {r s : ℕ} {H : UnitaryPair r s} {Y : Representations.{0} H.pair}

theorem merge_compact {I : Columns} (A C : Columns) (ha : 0 < m+n)
    (hk : m = 0 ∨ n = 0) (hs : Signature I m n)
    (hf : Fair I) {u : ℤ} (he : entries I = string u (m+n))
    (hJ : Signature (A ++ I ++ C) r s) :
    Induces H (A ++ I ++ C) Y ↔
    Induces H (A ++ [outside m n ha u] ++ C) Y := by
  let c := outside m n ha u
  have ht : Signature [c] m n := ⟨rfl,rfl⟩
  have hc : Admissible [c] := List.pairwise_singleton _ _
  obtain ⟨G⟩ := Upq.External.standardPair m n
  have hu : upper A + m + upper C = r := by simpa [hs.1,add_assoc] using hJ.1
  have hv : lower A + n + lower C = s := by simpa [hs.2,add_assoc] using hJ.2
  rw [consecutive H G A C ha hu hv hs hf.admissible Y,consecutive H G A C ha hu hv ht hc Y]
  have h (J : Columns) (hs' : Signature J m n) (ha' : Admissible J) (he' : ∀ i, exponent J i = u)
      (X : Representations.{0} G.pair) :
      Induces G (shift (-(rank C:ℤ)) J) X ↔ Nonempty (X ≅ DetPower.line G (u + -(rank C:ℤ))) := by
    apply DetPower.compact_line hk (hs'.shift _) (ha'.shift _)
    intro i
    obtain ⟨j,rfl⟩ := (Layout.shiftIndex J (-(rank C:ℤ))).surjective i
    rw [Layout.shift_exp,he']
  refine exists_congr fun X ↦ and_congr_left' ((h I hs hf.admissible
    (compact_exponents hf he) X).trans (h [c] ht hc ?_ X).symm)
  intro i
  have h₀ : i = ⟨0,by simp⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show i.val < 1 from i.isLt)))
  rw [h₀]
  simp [exponent,c,outside]

end Upq.Aq

end
