import ClassicalFPP.MatrixSupportedLie
import Upq.Aq.MatrixEntries
import ClassicalFPP.SectionFourPBWCenterProjection

/-! # Matrix units for the subalgebras of a grading -/

noncomputable section
open ClassicalFPP ClassicalFPP.ParabolicPBW
open scoped Classical
namespace Upq.Aq.Central
attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

section
variable {n : ℕ}
variable (E : g ≃ₗ⁅ℂ⁆ Matrix (Fin n) (Fin n) ℂ) (R : Fin n → Fin n → Prop)

section
variable (u : Submodule ℂ g)

theorem eigen (h : Entries E R u) (d : Fin n → ℝ) (a : Slots R) :
    ⁅E.symm (Matrix.diagonal fun i ↦ (d i : ℂ)),(basis E R u h a).val⁆ =
      ((d a.val.1 : ℂ) - d a.val.2) • (basis E R u h a).val := by
  apply E.toLinearEquiv.injective
  change E ⁅_,_⁆ = E (_ • _)
  rw [E.map_lie,map_smul,E.apply_symm_apply,unit,
    Langlands.RealCoveringGroups.matrixDiagonal_lie_single]
end

section
/-! ## The congruence modulo the ideal of strictly positive matrices -/

variable (d : Fin n → ℝ)

def nonpositive : LieSubalgebra ℂ g :=
  (matrixSupportedLie (fun i j ↦ d i ≤ d j) (fun _ _ _ ↦ le_trans)).comap E.toLieHom

variable {u l : LieSubalgebra ℂ g}

theorem complement (h : Entries E (fun i j ↦ d i > d j) u.toSubmodule) :
    IsCompl u.toSubmodule (nonpositive E d).toSubmodule :=
  complementary E _ h (fun x ↦ by
    change (∀ i j, ¬ d i ≤ d j → E x i j = 0) ↔ _
    simp only [not_le,gt_iff_lt])

abbrev rightIdeal (u : LieSubalgebra ℂ g) := Submodule.span ℂ
  {v : U g | ∃ (x : u) (w : U g), v = ι x.val * w}

theorem central_mem (hu : Entries E (fun i j ↦ d i > d j) u.toSubmodule)
    (hl : Entries E (fun i j ↦ d i = d j) l.toSubmodule) (z : Subalgebra.center ℂ (U g)) :
    z.val ∈ (inc l.incl).toLinearMap.range ⊔ rightIdeal u := by
  let T := fun i j ↦ d i ≤ d j
  let S := fun i j ↦ d i > d j
  let : LinearOrder (Slots S) := linearOrderOfSTO WellOrderingRel
  let : LinearOrder (Slots T) := linearOrderOfSTO WellOrderingRel
  have ht : Entries E T (nonpositive E d).toSubmodule := fun _ ↦ Iff.rfl
  refine central_mem_levi_sup_positive_of_weighted_bases u (nonpositive E d) l
    (complement E d hu) (basis E S _ hu) (basis E T _ ht)
    (E.symm (Matrix.diagonal fun i ↦ (d i : ℂ))) _ _
    (eigen E S _ hu d) (eigen E T _ ht d) ?_ ?_ z
  · intro a
    rw [Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,sub_nonpos]
    exact a.property
  intro a h
  rw [Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re,sub_eq_zero] at h
  apply (hl _).mpr
  intro i j hij
  rw [unit,Matrix.single_apply,if_neg]
  rintro ⟨rfl,rfl⟩
  exact hij h
end
end

/-! ## The relative Harish–Chandra projection for a parabolic with a Levi retraction -/

structure Split (r l u m : LieSubalgebra ℂ g) where
  compl : IsCompl r.toSubmodule m.toSubmodule
  le : l ≤ r
  sub : u ≤ r
  proj : r →ₗ⁅ℂ⁆ l
  fix : ∀ x, proj (LieSubalgebra.inclusion le x) = x
  kill : ∀ x : u, proj ⟨x.val,sub x.property⟩ = 0
  normal : ∀ (x : l) (y : m), ⁅x.val,y.val⁆ ∈ m
  mem : ∀ z : Subalgebra.center ℂ (U g),
    z.val ∈ (inc l.incl).toLinearMap.range ⊔ rightIdeal u

namespace Split
variable {r l u m : LieSubalgebra ℂ g} (Q : Split r l u m)

abbrev π := projection Q.compl Q.proj

/-- FPP's relative projection together with both of its defining identities. -/
abbrev projectionData :=
  SectionFour.pbwCenterProjection r l m u Q.compl Q.proj Q.le Q.sub Q.fix Q.kill Q.normal Q.mem

abbrev centralProjection := Q.projectionData.val

@[simp] theorem centralProjection_coe (z : Subalgebra.center ℂ (U g)) :
    (centralProjection Q z : U l) = Q.π z.val := Q.projectionData.property.1 z

theorem central_projection_congruence (z : Subalgebra.center ℂ (U g)) :
    (z : U g) - inc l.incl (Q.π z.val) ∈ rightIdeal u := by
  rw [← Q.centralProjection_coe]
  exact Q.projectionData.property.2 z

end Split

end Upq.Aq.Central

end
