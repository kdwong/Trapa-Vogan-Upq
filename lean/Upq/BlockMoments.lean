import Upq.BlockPositive
import Upq.EndpointMoments
import Upq.ShiftedRegularity

/-! # The matrix coefficients of the two-block formula (70) -/

noncomputable section
open Finset LinearMap
open scoped InnerProductSpace
namespace Upq.Angular
variable {n : ℕ} {L : Space n} {M : Space (n+1)} {A : Order n} {D : Rows}
namespace Order
open Hermitian
variable {x : Row} {k : Fin (n+1)} {R : Rows} (F : L.HeadFace M x.γ)
    (hl : L.Rational) (hm : M.Rational) {p q : L.Bundle}

include hm in
theorem blocks_action (A : Order n) (z : ℝ) (v : L.Bundle × L.Bundle) :
    A.frontP x x.u x.v 0 M z (F.pairMap v) =
      F.pairMap (blocks (A.P L z) (L.K x.γ) (x.u-z) (x.v-z) v) := by
  obtain ⟨p,q⟩ := v
  rw [blocks_apply]
  change A.frontP _ _ _ _ _ _ (F.pair p q) = F.pair _ _
  rw [A.head_action x F hm]
  push_cast
  congr 1
  · module
  · simp only [map_sub,map_smul,map_add]
    module

include hm in
theorem blocks_powers (A : Order n) (z : ℝ) (p : L.Bundle) (m : ℕ) :
    (A.frontP x x.u x.v 0 M z ^ m) (F.lift p) =
    F.pairMap ((blocks (A.P L z) (L.K x.γ) (x.u-z) (x.v-z) ^ m) (initialPair (L.K x.γ) p)) := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ m ih =>
    rw [pow_succ',pow_succ' (blocks _ _ _ _),Module.End.mul_apply,Module.End.mul_apply,
      ih,blocks_action F hm]

include hl hm in
theorem pair_difference (ha : A.Presents D) {v : L.Bundle × L.Bundle}
    (hv : v ∈ (L.defining.weight A.γ).prod (L.defining.weight A.γ))
    (hq : q ∈ L.defining.weight A.γ) :
    ⟪F.pairMap v,F.lift (A.H L.defining q)⟫_ℂ =
    ⟪differenceMap (A.H L.defining) (L.K x.γ) v,q⟫_ℂ := by
  obtain ⟨r,t⟩ := v
  rw [differenceMap_apply,inner_sub_left,F.lift_apply]
  change ⟪F.pair r t,F.pair _ _⟫_ℂ = _
  rw [F.pair_inner hm,inner_neg_right,← Space.K_symmetric hl,← sub_eq_add_neg,
    hermitian ha hl.defining (Space.K_weight hl hv.1 x.γ) hq,
    hermitian ha hl.defining (Space.K_weight hl hv.2 x.γ) hq]

include hl hm in
theorem below_comparison (ha : A.Presents D) (hs : (A.prepend x k).Presents R)
    (hb : ∀ i, A.γ i ≤ x.γ) {z : ℝ} (hz : z < x.v) :
    BlockComparison (L.defining.weight A.γ) (M.defining.weight (A.prepend x k).γ)
      (A.H L.defining) (L.K x.γ) (A.P L z) ((A.prepend x k).H M.defining)
      ((A.prepend x k).P M z) F.lift (x.u-z) (x.v-z) := by
  have hu : (x.v:ℝ) ≤ x.u := by exact_mod_cast x.valid
  refine ⟨sub_pos.mpr (hz.trans_le hu),sub_pos.mpr hz,fun _ ↦ A.H_weight hl.defining,
    fun _ hv ↦ Space.K_weight hl hv _,fun _ ↦ A.P_weight hl z,
    fun _ ↦ (A.prepend x k).P_weight hm z,fun _ ↦ lift_weight hl hm x k F,
    Space.K_opposition hl _ _,?_⟩
  intro p hp q hq m
  have hh := full_moments F hl hm hs hb hp hq (Or.inl ⟨rfl,rfl⟩) z m
  rw [hh,blocks_powers F hm]
  clear hh
  symm
  apply pair_difference F hl hm ha _ hq
  induction m with
  | zero =>
    rw [pow_zero,Module.End.one_apply]
    exact ⟨hp,Submodule.neg_mem _ (Space.K_weight hl hp _)⟩
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact blocks_stable (fun _ ↦ A.P_weight hl z) (fun _ hv ↦ Space.K_weight hl hv _) _ _ _ ih

end Order
end Upq.Angular
