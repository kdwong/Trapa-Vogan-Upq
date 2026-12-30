import Upq.CompactFace
import Upq.DefiningRational

/-! # The defining factor supported on the first n coordinates -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space.Face
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ} (F : Face L M b)

def inclusion : L.Bundle →ₗ[ℂ] M.Bundle :=
  M.assemble (Fin.snoc (α := fun _ ↦ L.Bundle →ₗ[ℂ] M.V) (fun i ↦ F.f ∘ₗ L.component i) 0)

@[simp] theorem component (x : L.Bundle) (i : Fin n) :
    M.component i.castSucc (F.inclusion x) = F.f (L.component i x) := by
  simp [inclusion,assemble_apply]

@[simp] theorem component_last (x : L.Bundle) :
    M.component (Fin.last n) (F.inclusion x) = 0 := by simp [inclusion,assemble_apply]

def defining : Face L.defining M.defining b where
  f := F.inclusion
  isometry := by
    intro v w
    rw [M.bundle_inner,L.bundle_inner,Fin.sum_univ_castSucc]
    simp [F.isometry]
  old := by
    intro i j v
    apply M.bundle_ext
    intro a
    induction a using Fin.lastCases with
    | last => rw [M.defining_apply]; simp
    | cast a =>
      rw [M.defining_apply,F.component,F.component,F.component,F.old,L.defining_apply,map_add]
      simp only [Fin.castSucc_inj]
      split <;> simp
  last := by
    intro v
    apply M.bundle_ext
    intro a
    induction a using Fin.lastCases with
    | last => rw [M.defining_apply,map_smul]; simp
    | cast a =>
      rw [M.defining_apply,map_smul,F.component,F.last]
      simp
  cross := by
    intro i v
    apply M.bundle_ext
    intro a
    induction a using Fin.lastCases with
    | last => rw [M.defining_apply]; simp
    | cast a => rw [M.defining_apply,F.component,F.cross]; simp

end Upq.Angular.Space.Face
