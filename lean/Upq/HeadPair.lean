import Upq.FirstLowering

/-! # The two summands in the auxiliary representation after adjoining a row -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular.Space
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {b : ℤ}
namespace HeadFace
variable (F : HeadFace L M b)

def pairMap : (L.Bundle × L.Bundle) →ₗ[ℂ] M.Bundle :=
  M.assemble (Fin.cons (α := fun _ ↦ (L.Bundle × L.Bundle) →ₗ[ℂ] M.V)
    (F.lower ∘ₗ LinearMap.fst ℂ _ _) (fun i ↦ F.f ∘ₗ L.component i ∘ₗ LinearMap.snd ℂ _ _))

abbrev pair (p q : L.Bundle) := F.pairMap (p,q)

@[simp] theorem pair_zero (p q : L.Bundle) :
    M.component 0 (F.pair p q) = F.lower p := by
  simp [pair,pairMap,assemble_apply]

@[simp] theorem pair_succ (p q : L.Bundle) (i : Fin n) :
    M.component i.succ (F.pair p q) = F.f (L.component i q) := by
  simp [pair,pairMap,assemble_apply]

theorem pair_inner (hm : M.Rational) (p q r s : L.Bundle) :
    ⟪F.pair p q,F.pair r s⟫_ℂ = ⟪L.K b p,r⟫_ℂ + ⟪q,s⟫_ℂ := by
  have h : ⟪F.lower p,F.lower r⟫_ℂ = ⟪L.K b p,r⟫_ℂ := by
    rw [F.lower_apply r,inner_sum,L.bundle_inner]
    apply sum_congr rfl
    intro i _
    rw [← hm.hermitian,F.cross_lower hm,F.isometry]
  rw [M.bundle_inner,Fin.sum_univ_succ,pair_zero,pair_zero,h,L.bundle_inner q s]
  simp only [F.pair_succ,F.isometry]

def lift : L.Bundle →ₗ[ℂ] M.Bundle :=
  F.pairMap ∘ₗ (LinearMap.id.prod (-(L.K b)))

theorem lift_apply (x : L.Bundle) : F.lift x = F.pair x (-(L.K b x)) := rfl

theorem pair_old (hm : M.Rational) (i j : Fin n) (p q : L.Bundle) :
    M.defining.E i.succ j.succ (F.pair p q) =
      F.pair (L.defining.E i j p) (L.defining.E i j q) := by
  apply M.bundle_ext
  intro k
  induction k using Fin.cases with
  | zero => simp [M.defining_apply,F.old_lower hm]
  | succ k =>
    simp only [M.defining_apply,F.pair_succ,F.old,L.defining_apply,map_add,Fin.succ_inj]
    split <;> simp

theorem pair_first (hm : M.Rational) (p q : L.Bundle) :
    M.defining.E 0 0 (F.pair p q) = (b:ℂ) • F.pair p q := by
  apply M.bundle_ext
  intro k
  induction k using Fin.cases with
  | zero =>
    rw [M.defining_apply,map_smul,F.pair_zero,F.first_lower hm,if_pos rfl,sub_smul,one_smul,
      sub_add_cancel]
  | succ k =>
    rw [M.defining_apply,map_smul,F.pair_succ,F.first,if_neg (Fin.succ_ne_zero _).symm,add_zero]

def defining (hl : L.Rational) (hm : M.Rational) : HeadMap L.defining M.defining b where
  f := F.lift
  old := by
    intro i j x
    rw [lift_apply,lift_apply,pair_old _ hm,map_neg,K_equivariant hl]
  first := fun x ↦ F.pair_first hm x _
  cross := by
    intro i x
    rw [lift_apply]
    apply M.bundle_ext
    intro k
    induction k using Fin.cases with
    | zero => simp [M.defining_apply,F.cross_lower hm]
    | succ k => simp [M.defining_apply,F.cross,(Fin.succ_ne_zero k).symm]

end HeadFace
end Upq.Angular.Space
