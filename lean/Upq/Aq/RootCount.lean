import AlgebraicFPP.Symplectic.RelativeBlockKernel
import Upq.Aq.MatrixEntries
import Upq.Aq.CoordinatesMap
import Upq.Tangent
import Upq.Aq.Degrees

/-! # Compact directions in the nilradical -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

namespace Layout
variable (d : Layout J p q)

def compactRoot (i j : Fin (p+q)) : Prop :=
  (i.val < p ↔ j.val < p) ∧ d.block i < d.block j

abbrev compactRoots := {ij : Fin (p+q) × Fin (p+q) // d.compactRoot ij.1 ij.2}

end Layout

namespace Parabolic
open UnitaryMatrixCoordinates.BlockInductionCoordinates.RelativeCoordinates (relative_kernel_iff)
variable (P : Parabolic G J)

theorem radical_iff (x : G.g) :
    x ∈ LinearMap.range P.N.radicalEmbedding ↔
      P.layout.supported (· < ·) (G.coords.lie x) := by
  constructor
  · intro h i j hij
    rw [P.N.radical_range] at h
    obtain ⟨y,hy,rfl⟩ := h
    rcases lt_or_eq_of_le (le_of_not_gt hij) with hl|he
    · exact (P.parabolic_entries _).mp y.property i j hl
    have hz : P.N.projection y = 0 := hy
    simpa [hz,he] using (P.projection_entries y i j).symm
  intro h
  let y : P.N.parabolic := ⟨x,(P.parabolic_entries _).mpr fun i j hij ↦ h _ _ (not_lt.mpr hij.le)⟩
  refine (relative_kernel_iff (N := P.N) y).mp (Subtype.ext (G.coords.lie.injective ?_))
  change G.coords.lie (P.N.projection y).val = G.coords.lie 0
  ext i j
  rw [P.projection_entries,map_zero,Matrix.zero_apply]
  split
  next he => exact h i j (not_lt.mpr he.ge)
  · rfl

abbrev compactPart : Submodule ℂ G.g :=
  LinearMap.range P.N.radicalEmbedding ⊓ LinearMap.range G.pair.inclusion.toLinearMap

theorem compactPart_iff (x : G.g) :
    x ∈ P.compactPart ↔ ∀ i j, ¬ P.layout.compactRoot i j → G.coords.lie x i j = 0 := by
  rw [compactPart,Submodule.mem_inf,radical_iff,Rows.compact_iff]
  constructor
  · rintro ⟨a,b⟩ i j h
    by_cases h₁ : P.layout.block i < P.layout.block j
    · exact b i j (fun e ↦ h ⟨e,h₁⟩)
    exact a i j h₁
  intro h
  exact ⟨fun i j h' ↦ h i j (fun e ↦ h' e.2),fun i j h' ↦ h i j (fun e ↦ h' e.1)⟩

theorem degree_card : P.N.degree = Fintype.card P.layout.compactRoots :=
  (Central.coordinates G.coords.lie P.layout.compactRoot P.compactPart
    P.compactPart_iff).finrank_eq.trans
    (Module.finrank_pi ℂ)

end Parabolic

/-! ## The compact middle degree of an ordered signature -/

namespace Layout
open Finset Rows

def pairs (v : Fin p → Fin J.length) : ℕ :=
  ∑ i, ∑ j, if v i < v j then 1 else 0

def products (J : Columns) (f : Column → ℕ) : ℕ :=
  ∑ i : Fin J.length, ∑ j : Fin J.length, if i < j then f J[i] * f J[j] else 0

theorem pairs_eq (v : Fin p → Fin J.length) (f : Column → ℕ)
    (h : ∀ i, (univ.filter (fun j ↦ v j = i)).card = f J[i]) :
    pairs (J := J) v = products J f := by
  unfold pairs products
  rw [← sum_fiberwise' univ v (fun i ↦ ∑ a, if i < v a then (1:ℕ) else 0)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_const,smul_eq_mul,h,sum_boole,Nat.cast_id,fiber_card v (fun k ↦ i < k),mul_sum]
  simp only [h,mul_ite,mul_zero]

theorem products_cons (c : Column) (J : Columns) (f : Column → ℕ) :
    products (c::J) f = f c * (J.map f).sum + products J f := by
  unfold products
  simp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  congr 1
  · rw [Fin.sum_univ_succ]
    simp only [lt_self_iff_false,if_false,zero_add,Fin.succ_pos,if_true,
      ← mul_sum]
    congr 1
    exact column_sum J f
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_succ]
  simp

theorem products_degree (J : Columns) :
    products J Column.r + products J Column.s = degree J := by
  induction J with
  | nil => simp [products,degree]
  | cons c J ih =>
    rw [products_cons,products_cons,degree,← ih,Aq.upper,Aq.lower]
    ac_rfl

theorem sum_rows (f : Fin (p+q) → ℕ) : ∑ i, f i =
    ∑ i, f (first q i) + ∑ j, f (second p j) := by
  rw [← Equiv.sum_comp finSumFinEquiv f,Fintype.sum_sum_type]

theorem card_compactRoots (d : Layout J p q) :
    Fintype.card d.compactRoots = degree J := by
  change Fintype.card {ij : Fin (p+q) × Fin (p+q) // d.compactRoot ij.1 ij.2} = _
  rw [Fintype.card_subtype,← Nat.cast_id ((univ.filter _).card),← sum_boole,
    Fintype.sum_prod_type]
  rw [← products_degree,← pairs_eq d.top _ d.top_count,← pairs_eq d.bot _ d.bot_count]
  simp_rw [sum_rows (p := p) (q := q)]
  simp only [compactRoot,first_lt,not_lt.mpr (le_second _),true_iff,iff_true,
    true_and,false_and,if_false,sum_const_zero,add_zero,zero_add]
  simp [pairs,Layout.block,first,second]

end Layout

theorem Parabolic.degree_eq (P : Parabolic G J) : P.N.degree = degree J :=
  P.degree_card.trans P.layout.card_compactRoots

end Upq.Aq

end
