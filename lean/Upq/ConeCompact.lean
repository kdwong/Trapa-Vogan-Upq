import Upq.ConeSpectrum
import Upq.Tensors

/-! # The two central operators on a locally finite compact module -/

noncomputable section
open ClassicalFPP Finset Module
open scoped ComplexConjugate
namespace Upq.Angular.Cone
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

open Upq.Compact.Split
variable {X : Fin (d+1) → Fin (d+1) → End ℂ V} {B : Metric V}
  {S T : Submodule ℂ V} {m z a : ℂ}

def tr (X : Fin (d+1) → Fin (d+1) → End ℂ V) : End ℂ V := ∑ i, X i i

theorem tr_apply (v : V) : tr X v = ∑ i, X i i v := by simp only [tr,LinearMap.sum_apply]

def Stable (X : Fin (d+1) → Fin (d+1) → End ℂ V) (S : Submodule ℂ V) : Prop :=
  ∀ i j, ∀ v ∈ S, X i j v ∈ S

def Scalar (X : Fin (d+1) → Fin (d+1) → End ℂ V) (S : Submodule ℂ V) (m z : ℂ) : Prop :=
  ∀ v ∈ S, tr X v = m • v ∧ quad X v = z • v

structure CompactAction (X : Fin (d+1) → Fin (d+1) → End ℂ V) (B : Metric V) : Prop where
  bracket : TensorPair.MatrixUnits X
  adj : ∀ i j x y, B.H (X i j x) y = B.H x (X j i y)
  finite : ∀ x, ∃ S : Submodule ℂ V, x ∈ S ∧ Stable X S ∧ FiniteDimensional ℂ S

namespace CompactAction
variable (h : CompactAction X B)
include h

theorem tr_commute (i j : Fin (d+1)) (v : V) : X i j (tr X v) = tr X (X i j v) := by
  apply sub_eq_zero.mp
  rw [tr_apply,tr_apply,map_sum,← sum_sub_distrib]
  simp only [h.bracket i j]
  simp only [sum_sub_distrib,
    sum_ite_eq,mem_univ,if_true,sub_self]

theorem tr_self (v w : V) : B.H (tr X v) w = B.H v (tr X w) := by
  simp only [tr_apply,map_sum,LinearMap.sum_apply,h.adj]

theorem quad_self (v w : V) : B.H (quad X v) w = B.H v (quad X w) := by
  simp only [quad_apply,map_sum,LinearMap.sum_apply,h.adj]

omit h in
private theorem invariant {A : End ℂ V}
    (hc : ∀ i j v, X i j (A v) = A (X i j v)) (hs : Stable X S) (a : ℂ) :
    Stable X (S ⊓ A.eigenspace a) := by
  intro i j v hv
  exact ⟨hs i j v hv.1,End.mem_eigenspace_iff.mpr (by
    rw [← hc,End.mem_eigenspace_iff.mp hv.2,map_smul])⟩

/-- Reduction to finite submodules on which the two central
elements act by scalars. The reduction respects any stable subspace. -/
theorem induction (hs : Stable X S) (T : Submodule ℂ V)
    (he : ∀ (W : Submodule ℂ V) [FiniteDimensional ℂ W], W ≤ S → Stable X W →
      ∀ m z, Scalar X W m z → W ≤ T) : S ≤ T := by
  intro v hv
  obtain ⟨U,hu,ht,hf⟩ := h.finite v
  let W := S ⊓ U
  have hw : Stable X W := fun i j x hx ↦ ⟨hs i j x hx.1,ht i j x hx.2⟩
  let := Submodule.finiteDimensional_of_le (show W ≤ U from inf_le_right)
  suffices W ≤ T from this ⟨hv,hu⟩
  refine B.span W (tr X) (fun x hx ↦ by rw [tr_apply]; exact W.sum_mem fun i _ ↦ hw i i x hx)
    h.tr_self T ?_
  intro m x hx hmx
  let L := W ⊓ (tr X).eigenspace m
  have hl : Stable X L := invariant h.tr_commute hw m
  let := Submodule.finiteDimensional_of_le (show L ≤ W from inf_le_left)
  suffices L ≤ T from this ⟨hx,End.mem_eigenspace_iff.mpr hmx⟩
  refine B.span L (quad X) (fun y hy ↦ ?_) h.quad_self T ?_
  · rw [quad_apply]
    exact L.sum_mem fun i _ ↦ L.sum_mem fun j _ ↦ hl i j _ (hl j i y hy)
  intro z y hy hzy
  let D := L ⊓ (quad X).eigenspace z
  let := Submodule.finiteDimensional_of_le (show D ≤ L from inf_le_left)
  have hd : Stable X D := invariant (central X h.bracket) hl z
  exact he D (fun _ h ↦ h.1.1.1) hd m z
    (fun _ h ↦ ⟨End.mem_eigenspace_iff.mp h.1.2,End.mem_eigenspace_iff.mp h.2⟩)
    ⟨hy,End.mem_eigenspace_iff.mpr hzy⟩

end CompactAction
end Upq.Angular.Cone
end
