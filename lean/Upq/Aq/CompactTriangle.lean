import Upq.Aq.RationalHighest
import Upq.Aq.CompactMaximum

/-! # A choice of positive roots on the compact Levi subgroup -/

noncomputable section
open ClassicalFPP Finset
open scoped Classical
namespace Upq.Aq.Parabolic
open Rows
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {J : Columns} {G : UnitaryPair p q} (P : Parabolic G J)
local notation "ι" => Fin (p+q)

def compactUnit (i j : ι) (hr : i.val < p ↔ j.val < p)
    (hb : P.layout.block i = P.layout.block j) : P.compactLevi :=
  ⟨unit G i j,(P.mem_compactLevi _).mpr <| by
    have he : (unit G i j).val = G.coords.generatorUnit i j := by
      exact G.coords.lie.injective ((unit_single G i j).trans <| by
        rw [if_pos hr]
        exact (G.coords.lie_generatorUnit i j).symm)
    rw [he]
    exact (P.unitAt hb).property⟩

theorem compactUnit_matrix (i j : ι) (hr hb) :
    G.coords.lie (P.compactUnit i j hr hb).val.val = Matrix.single i j 1 :=
  (unit_single G i j).trans (by rw [if_pos hr])

theorem compactUnit_levi (i j : ι) (hr hb) :
    P.inLevi (P.compactUnit i j hr hb) = P.unitAt hb :=
  Subtype.ext (G.coords.lie.injective ((P.compactUnit_matrix i j hr hb).trans
    (G.coords.lie_generatorUnit i j).symm))

theorem by_units (S : Submodule ℂ P.compactLevi) (x : P.compactLevi)
    (h : ∀ i j hr hb, G.coords.lie x.val.val i j ≠ 0 → P.compactUnit i j hr hb ∈ S) :
    x ∈ S := by
  apply UnitarySection.mem_of_matrix_units
    (G.coords.lie.toLieHom.comp ((compactLie G).incl.comp P.compactLevi.incl))
    (G.coords.lie.injective.comp (Subtype.val_injective.comp Subtype.val_injective)) S x
  intro i j hn
  have hr : i.val < p ↔ j.val < p := by
    by_contra he
    exact hn ((compact_iff G _).mp x.val.property i j he)
  have hb : P.layout.block i = P.layout.block j := by
    by_contra he
    exact hn ((P.levi_entries _).mp (P.inLevi x).property i j he)
  exact ⟨_,h i j hr hb hn,P.compactUnit_matrix i j hr hb⟩

variable (R : Equiv.Perm (Fin (p+q)))

def triangular (x : P.compactLevi) : Prop :=
  ∀ i j, R.symm j < R.symm i → G.coords.lie x.val.val i j = 0

theorem triangular_diagonal (t : ι → ℂ) : P.triangular R (P.compactDiagonal t) := by
  intro i j h
  change G.coords.lie (diag G t).val i j = 0
  rw [diag_matrix,Matrix.diagonal_apply_ne _ (fun e ↦ h.ne (by rw [e]))]

def regular := P.compactDiagonal fun i ↦ -((R.symm i).val : ℂ)

theorem triangular_spans : Highest.Spanning (P.regular R) (P.triangular R) := by
  intro S ht hl
  apply top_unique
  intro x _
  apply P.by_units S x
  intro i j hr hb _
  rcases le_or_gt (R.symm i) (R.symm j) with he|he
  · apply ht
    intro a b hab
    rw [P.compactUnit_matrix,Matrix.single_apply,if_neg]
    rintro ⟨rfl,rfl⟩
    exact hab.not_ge he
  refine hl _ ((R.symm i).val - ((R.symm j).val : ℂ)) ?_ (Subtype.ext ?_)
  · simp only [Complex.sub_re,Complex.natCast_re,sub_pos]
    exact_mod_cast Fin.lt_def.mp he
  have h := unit_weight G (fun a ↦ -((R.symm a).val : ℂ)) i j
  rw [neg_sub_neg,← neg_sub] at h
  exact h

/-- It suffices to test the prescribed highest weight on the
diagonal and positive matrix units in each compact factor. -/
theorem highest_of_units {V : Type} [AddCommGroup V] [Module ℂ V]
    (A : P.compactLevi →ₗ[ℂ] Module.End ℂ V) (v : V) (d : ι → ℂ)
    (h : ∀ i j hr hb, R.symm i ≤ R.symm j →
      A (P.compactUnit i j hr hb) v = (if i = j then d i else 0) • v)
    (x : P.compactLevi) (hx : P.triangular R x) :
    A x v = (∑ i, d i * G.coords.lie x.val.val i i) • v := by
  let S : Submodule ℂ P.compactLevi :=
    { carrier := { y | A y v = (∑ i, d i * G.coords.lie y.val.val i i) • v }
      zero_mem' := by simp
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at *
        simp [ha,hb,mul_add,sum_add_distrib,add_smul]
      smul_mem' := by
        intro c a ha
        simp only [Set.mem_ofPred_eq] at *
        simp [ha,smul_smul,mul_left_comm (a := c),mul_sum] }
  apply P.by_units S x
  intro i j hr hb hn
  change A _ v = (∑ a, d a * G.coords.lie (P.compactUnit i j hr hb).val.val a a) • v
  rw [h i j hr hb (le_of_not_gt fun h ↦ hn (hx i j h)),P.compactUnit_matrix]
  simp [Matrix.single_apply,ite_and,mul_ite,eq_comm (a := j) (b := i)]

end Upq.Aq.Parabolic
end
