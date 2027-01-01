import Upq.GridExtension

/-! # The maps between oscillator spaces in successive ranks -/

noncomputable section
open ClassicalFPP MeasureTheory
open scoped ComplexConjugate
namespace Upq.Oscillator
open Cartan
variable {D : Datum} {P : Polar D.p D.q}
  {V : Type} [AddCommGroup V] [Module ℂ V] {r s : ℕ}
open CategoryTheory ClassicalFPP.Representations Langlands.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : Source D P} {a b : ℤ}
open PolynomialSpace
open Upq.Compact Submodule

open MvPolynomial Finset Grid

namespace Stage.Coordinates
variable {F : Stage S r s} {A : F.Actions} (C : Coordinates A a b)

variable {F' : Stage S (r+1) (s+1)} {A' : F'.Actions} (C' : Coordinates A' a b)
  (c : Columns r s)

def promote : F.E.Y →ₗ[ℂ] F'.E.Y :=
  C'.basis.toLinearMap.comp ((Grid.extend c).toLinearMap.comp C.basis.symm.toLinearMap)

theorem promote_basis (f) :
    C.promote C' c (C.basis f) = C'.basis (Grid.extend c f) := by simp [promote]

set_option maxHeartbeats 500000 in
def insertion : F.E.poly.Inclusion F'.E.poly c where
  map := C.promote C' c
  injective := C'.basis.injective.comp ((extension_injective c).comp C.basis.symm.injective)
  grade d x := by
    obtain ⟨f,rfl⟩ := C.basis.surjective x
    rw [promote_basis,C.grade,C'.grade]
    exact extend_degree c
  old i j h x := by
    obtain ⟨f,rfl⟩ := C.basis.surjective x
    have he : sign (c.old i) = sign (c.old j) := by rw [sign_old,sign_old,h]
    have hw : entry (vacuum (r+1) (s+1) 0 (D.q-D.p)) (c.old i) =
        entry (vacuum r s 0 (D.q-D.p)) i := by cases i <;> rfl
    rw [promote_basis,C'.target_action _ _ he,C.target_action _ _ h,promote_basis,
      col_extend,hw]
    simp only [c.injective.eq_iff,map_add,map_smul]
  top x := by
    obtain ⟨f,rfl⟩ := C.basis.surjective x
    rw [promote_basis,C'.target_action _ _ rfl,col_vacant c _ (top_vacant c)]
    simp [vacuum]
  bottom x := by
    obtain ⟨f,rfl⟩ := C.basis.surjective x
    rw [promote_basis,C'.target_action _ _ rfl,col_vacant c _ (bottom_vacant c)]
    simp [vacuum]

theorem source_intertwines (hd : (r : ℤ)-s = a-b) :
    Compact.Intertwines A.U A'.U (C.insertion C' c).map := by
  rintro ⟨⟨i,j⟩,h⟩ x
  obtain ⟨f,rfl⟩ := C.basis.surjective x
  change C.promote C' c (A.U i j (C.basis f)) = A'.U i j (C.promote C' c (C.basis f))
  rw [C.source_action hd _ _ h,promote_basis,promote_basis,C'.source_action (by omega) _ _ h,
    row_extend,map_add,map_smul]

end Stage.Coordinates
end Upq.Oscillator
end
