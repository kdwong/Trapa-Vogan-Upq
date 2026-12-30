import Upq.Aq.Relabel
import Upq.Aq.RecognizeLine

/-! # Assigning the exponents of an arbitrary line without changing the parabolic -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}
open CategoryTheory

namespace Layout
variable (J) (w : Fin J.length → ℤ)

/-- The bottom of each string is its determinant exponent plus the rank to its right. -/
def parameters : Columns := List.ofFn fun i : Fin J.length ↦
  { J[i] with low := w i + rank (J.drop (i.val+1)) }

def index : Fin J.length ≃ Fin (parameters J w).length :=
  finCongr (by simp [parameters])

theorem parameter (t : Fin J.length) :
    (parameters J w)[index J w t] =
      { J[t] with low := w t + rank (J.drop (t.val+1)) } := by
  simp [parameters,index]
  exact ⟨rfl,rfl,rfl⟩

theorem size_list : (parameters J w).map Column.size = J.map Column.size := by
  rw [parameters,List.map_ofFn]
  conv => rhs; rw [← List.ofFn_get J,List.map_ofFn]
  rfl

theorem actual_exponent (t : Fin J.length) :
    exponent (parameters J w) (index J w t) = w t := by
  rw [exponent,parameter]
  have hr : rank ((parameters J w).drop ((index J w t).val+1)) =
      rank (J.drop (t.val+1)) := by
    rw [rank,rank,List.map_drop,List.map_drop,size_list]
    rfl
  rw [hr,add_sub_cancel_right]

variable {J} (d : Layout J p q)

def assign : Layout (parameters J w) p q :=
  d.relabel (index J w) (by intro i; rw [parameter]) (by intro i; rw [parameter])

theorem assign_block (i) : (d.assign w).block i = index J w (d.block i) :=
  d.relabel_block _ _ _ i

end Layout

namespace Parabolic

section
open Layout
variable (P : Parabolic G J) (w : Fin J.length → ℤ)

def assign : Parabolic G (parameters J w) :=
  P.relabel (P.layout.assign w) fun i ↦ by rw [P.layout.assign_block]; rfl

theorem character_exists {Z : Representations.{0} P.pair} (hz : Module.finrank ℂ Z.V = 1) :
    ∃ w, (P.assign w).character Z := by
  obtain ⟨u,hu⟩ := P.integral_traces hz
  refine ⟨u,(P.assign u).character_of_traces hz ?_⟩
  intro x v
  change Z.action x v = (P.layout.assign u).traces (G.coords.lie x.val) • v
  simp only [Layout.traces,assign_block,actual_exponent]
  exact hu x v
end

section
/-! ## The weakly fair inequalities for an arbitrary one-dimensional representation -/

local notation "𝓘" => Fin (p+q)
variable (P : Parabolic G J) {Z : Representations.{0} P.pair}


/-- For each root of the nilradical the coroot acts on the line, after
the half-sum shift, by a nonnegative real scalar. -/
def WeakDominance (Z : Representations.{0} P.pair) : Prop :=
  ∀ i j, P.layout.block i < P.layout.block j →
    ∃ r : ℝ, 0 ≤ r ∧ ∀ v : Z.V,
      Z.action (P.diagonal i - P.diagonal j) v +
        ((P.rhoU i - P.rhoU j : ℝ) : ℂ) • v = (r : ℂ) • v

theorem differential_weight (h : P.character Z) (i : 𝓘) (v : Z.V) :
    Z.action (P.diagonal i) v = (exponent J (P.layout.block i) : ℂ) • v := by
  rw [h.2.1,P.diagonal_matrix,Layout.traces,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  simp

theorem shifted_action (h : P.character Z) (i j : 𝓘) (v : Z.V) :
    Z.action (P.diagonal i - P.diagonal j) v +
      ((P.rhoU i - P.rhoU j : ℝ) : ℂ) • v =
        ((P.lambdaRho i - P.lambdaRho j : ℝ) : ℂ) • v := by
  rw [map_sub,LinearMap.sub_apply,P.differential_weight h,P.differential_weight h,
    ← sub_smul,← add_smul]
  simp only [lambdaRho,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_intCast]
  congr 1
  ring

theorem weakDominance_iff (h : P.character Z) : P.WeakDominance Z ↔ P.WeaklyFair := by
  constructor
  · intro hf a
    obtain ⟨r,hr,he⟩ := hf _ _ a.property
    let := FiniteDimensional.of_finrank_eq_succ h.1
    let b := Module.finBasisOfFinrankEq ℂ Z.V h.1
    have eq := he (b 0)
    rw [P.shifted_action h] at eq
    have hc := Complex.ofReal_injective (smul_left_injective ℂ (b.ne_zero 0) eq)
    exact hc.symm ▸ hr
  intro hf i j hij
  exact ⟨_,hf ⟨(i,j),hij⟩,P.shifted_action h i j⟩

theorem assign_rho (w : Fin J.length → ℤ) (i : 𝓘) :
    (P.assign w).rhoU i = P.rhoU i := by
  simp only [rhoU,assign,Parabolic.relabel,Layout.assign_block,Fin.lt_def]
  rfl

theorem assign_dominance (w : Fin J.length → ℤ) :
    (P.assign w).WeakDominance Z ↔ P.WeakDominance Z := by
  have hb (i j : 𝓘) : (P.assign w).layout.block i < (P.assign w).layout.block j ↔
      P.layout.block i < P.layout.block j := by
    simp only [assign,Parabolic.relabel,Layout.assign_block,Fin.lt_def]
    rfl
  have hd (i : 𝓘) : (P.assign w).diagonal i = P.diagonal i := rfl
  simp only [WeakDominance,hb,assign_rho,hd]
  exact Iff.rfl
end

end Parabolic

section
/-! ## The weakly fair presentation with unrestricted one-dimensional characters -/

theorem Parabolic.unitary_line (P : Parabolic G J) {Z : Representations.{0} P.pair}
    (hz : Module.finrank ℂ Z.V = 1) : Z.IsUnitarizable P.conjugation := by
  obtain ⟨w,h⟩ := P.character_exists hz
  exact (P.assign w).unitary h

variable {X : Representations.{0} G.pair}

theorem presentation_iff_characters (h : Nontrivial X.V) :
    Presentation G X ↔
      ∃ (J : Columns) (P : Parabolic G J) (Z : Representations.{0} P.pair),
        P.ThetaStable ∧ Module.finrank ℂ Z.V = 1 ∧ Z.IsUnitarizable P.conjugation ∧
        P.WeakDominance Z ∧
          Nonempty (X ≅ (P.N.rightInductionFunctor G.algebraic.preservesBracket P.N.degree).obj Z) := by
  rw [presentation_iff h]
  constructor
  · rintro ⟨J,_,P,Z,ht,hz,hu,hf,he⟩
    exact ⟨J,P,Z,ht,hz.1,hu,(P.weakDominance_iff hz).mpr hf,he⟩
  rintro ⟨J,P,Z,ht,hz,hu,hf,he⟩
  obtain ⟨w,hw⟩ := P.character_exists hz
  refine ⟨_,(P.assign w).layout.signature,P.assign w,Z,ht,hw,hu,?_,he⟩
  exact ((P.assign w).weakDominance_iff hw).mp ((P.assign_dominance w).mpr hf)
end

end Upq.Aq

end
