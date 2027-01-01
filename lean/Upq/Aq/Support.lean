import Upq.Aq.CompactMaximum
import Upq.Aq.CoinducedAction
import Mathlib.Data.Fin.Tuple.Sort
import Upq.Aq.AdjacentRoots
import Upq.Aq.Minimum

/-! # The largest weight on an arbitrary compact diagonal -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

namespace Rows
attribute [local instance] AlgHom.convGroup
variable (G : UnitaryPair p q)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

local notation "𝔨" => compactLie G
local notation "𝓘" => Fin (p+q)
local notation "𝓜" => UnitaryMatrixLie p q


variable (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))

theorem conjugate_matrix (x : 𝔨) :
    G.coords.lie (atPoint (permutation G σ τ).ofConv (pair G).adjoint x).val =
      (G.coords.lie x.val).submatrix (reorder σ τ) (reorder σ τ) := by
  have he (k : 𝒜 →ₐ[ℂ] ℂ) (x : 𝔨) :
      (atPoint k (pair G).adjoint x).val = atPoint k G.pair.adjoint x.val :=
    letI := (pair G).adjoint
    letI := G.pair.adjoint
    (atPoint_natural k (compactLie G).incl.toLinearMap (adj G) x).symm
  rw [he,MatrixPair.adjoint,permutation_inverse,permutation_matrix,permutation_matrix,
    show reorder σ⁻¹ τ⁻¹ = (reorder σ τ).symm from rfl,Equiv.Perm.permMatrix,
    Equiv.Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem conjugate (t : 𝓘 → ℂ) :
    atPoint (permutation G σ τ).ofConv (pair G).adjoint (diag G t) =
      diag G (t ∘ reorder σ τ) := by
  apply Subtype.ext
  apply G.coords.lie.toLinearEquiv.injective
  change G.coords.lie (atPoint (permutation G σ τ).ofConv (pair G).adjoint (diag G t)).val = G.coords.lie (diag G _).val
  rw [conjugate_matrix,diag_matrix,diag_matrix]
  exact Matrix.submatrix_diagonal t (reorder σ τ) (reorder σ τ).injective

theorem conjugate_back (t : 𝓘 → ℂ) :
    atPoint (permutation G σ τ)⁻¹.ofConv (pair G).adjoint (diag G (t ∘ reorder σ τ)) =
      diag G t := by
  rw [← conjugate,← atPoint_convMul,inv_mul_cancel,atPoint_convOne]

variable {G} {μ : Dominant p q} {W : Representations.{0} (pair G)}

theorem Realizes.reorder_bound (h : Realizes G (G.rep μ) W) (t : 𝓘 → ℂ)
    (ht : Ordered (p := p) (q := q) (t ∘ reorder σ τ)) :
    GradeBound (W.action (diag G t)) (highestWeight μ (t ∘ reorder σ τ)).re := by
  let k := (permutation G σ τ)⁻¹
  intro S hS v
  obtain ⟨w,rfl⟩ := (LinearMap.GeneralLinearGroup.toLinearEquiv
    ((pointRepresentation W.coaction).asGroupHom k)).surjective v
  refine h.ordered _ ht (S.comap (atPoint k.ofConv W.coaction)) ?_ w
  intro z hz y hy
  apply hS z hz (atPoint k.ofConv W.coaction y)
  rw [← conjugate_back G σ τ t,← W.atPoint_action,hy,map_smul]

end Rows

section
/-! ## The central inequality of compact support, before taking prefixes -/

open Rows
namespace Parabolic
attribute [local instance] AlgHom.convGroup
variable (P : Parabolic G J)
local notation "𝔨" => compactLie G
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀

open LieCochain
variable (z : ℕ → ℤ)
local notation "𝓘" => Fin (p+q)
local notation "𝓜" => UnitaryMatrixLie p q

open BlockValues CategoryTheory

theorem chargeWeight_eq :
    P.chargeWeight z = (evaluate (inducing J 0) z : ℂ) := by
  rw [chargeWeight,Layout.traces,inducing_sum]
  simp only [Matrix.diagonal_apply_eq,weights]
  rw [P.layout.weight_sum (fun k ↦ (exponent J k : ℂ) * (z k : ℂ))]
  push_cast
  rfl

abbrev orderedWeights := P.weights z ∘ reorder (Tuple.sort P.layout.top) (Tuple.sort P.layout.bot)

theorem ordered_top (i : Fin p) :
    P.orderedWeights z (first q i) = z (P.layout.top (Tuple.sort P.layout.top i)) := by
  simp [orderedWeights,weights,reorder,Layout.block,first]

theorem ordered_bot (i : Fin q) :
    P.orderedWeights z (second p i) = z (P.layout.bot (Tuple.sort P.layout.bot i)) := by
  simp [orderedWeights,weights,reorder,Layout.block,second]

theorem ordered (hz : Antitone z) : Rows.Ordered (p := p) (q := q) (P.orderedWeights z) := by
  constructor
  · intro i j hij
    simp only [P.ordered_top,Complex.intCast_re]
    exact_mod_cast hz (show (P.layout.top (Tuple.sort P.layout.top i)).val ≤
      (P.layout.top (Tuple.sort P.layout.top j)).val from Tuple.monotone_sort P.layout.top hij)
  intro i j hij
  simp only [P.ordered_bot,Complex.intCast_re]
  exact_mod_cast hz (show (P.layout.bot (Tuple.sort P.layout.bot i)).val ≤
    (P.layout.bot (Tuple.sort P.layout.bot j)).val from Tuple.monotone_sort P.layout.bot hij)

variable {μ : Dominant p q} {x y : Row}

theorem highest_eq (hz : Antitone z) (hx : x.Label μ.val.top) (hy : y.Label μ.val.bottom) :
    highestWeight μ (P.orderedWeights z) = (evaluate (totals J x y) z : ℂ) := by
  simp only [highestWeight,ordered_top,ordered_bot,values z,Int.cast_add]
  rw [row Column.r z P.layout.top P.layout.top_count hz hx,
    row Column.s z P.layout.bot P.layout.bot_count hz hy]

theorem compact_inequality {X : Representations.{0} G.pair} {Z : Representations.{0} P.pair} {n : ℕ}
    (hZ : P.character Z)
    (e : X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket n).obj Z) (ho : Occurs G X x y)
    (hz : Antitone z) : evaluate (inducing J 0) z ≤ evaluate (totals J x y) z := by
  obtain ⟨μ,hx,hy,ho⟩ := ho
  obtain ⟨W,hW,h⟩ := P.cochain e ho
  have hm := hW.reorder_bound _ _ _ (P.ordered z hz)
  have he := P.necessary z hz hZ h hm
  change (P.chargeWeight z).re ≤ (highestWeight μ (P.orderedWeights z)).re at he
  rw [P.chargeWeight_eq,P.highest_eq z hz hx hy,
    Complex.intCast_re,Complex.intCast_re] at he
  exact_mod_cast he

end Parabolic
end

section
/-! ## Central support for an arbitrary derived degree of a character

The original rows already satisfy the central conditions. The
identity Weyl elements therefore suffice for the support implication
used in removing the exterior strings. -/

open CategoryTheory

theorem block_lengths (J : Columns) (x y : Row) :
    (inducing J 0).length = (totals J x y).length := by
  induction J generalizing x y with
  | nil => rfl
  | cons c J ih =>
    rw [inducing,totals,List.length_cons,List.length_cons,ih]

/-- Nonzero compact multiplicity implies dominance on every initial
union of columns. Neither a range hypothesis nor concentration is needed. -/
theorem Parabolic.raised (P : Parabolic G J) {Z : Representations.{0} P.pair}
    {X : Representations.{0} G.pair} {n : ℕ} {x y : Row}
    (hZ : P.character Z)
    (e : X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket n).obj Z) (ho : Occurs G X x y) :
    Raised (inducing J 0) (totals J x y) :=
  Raised.of_antitone (block_lengths J x y) (fun z ↦ P.compact_inequality z hZ e ho)

theorem Induces.support {X : Representations.{0} G.pair} {x y : Row}
    (h : Induces G J X) (ho : Occurs G X x y) : Supported J x y := by
  obtain ⟨P,Z,hZ,⟨e⟩⟩ := h
  exact ⟨x,y,_,_,Row.Dot.refl x,Row.Dot.refl y,P.raised hZ e ho⟩
end

end Upq.Aq

end
