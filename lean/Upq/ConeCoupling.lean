import Upq.ConeMoment

/-! # The split Casimir on the tensor product with the defining representation -/

noncomputable section
open ClassicalFPP Finset Module
open scoped ComplexConjugate
namespace Upq.Angular.Cone
variable {d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

open Upq.Compact.Split
variable {X : Fin (d+1) → Fin (d+1) → End ℂ V} {B : Metric V}
  {S T : Submodule ℂ V} {m z a : ℂ}

theorem Metric.nonneg (B : Metric V) (v : V) : 0 ≤ (B.H v v).re := by
  by_cases hv : v = 0
  · simp [hv]
  exact (B.pos _ hv).le

theorem Metric.real (B : Metric V) (v : V) : B.H v v = ((B.H v v).re : ℂ) := by
  have he : conj (B.H v v) = B.H v v := B.symm.eq v v
  exact (Complex.conj_eq_iff_re.mp he).symm

def Metric.copies (B : Metric V) (d : ℕ) : Metric (Fin (d+1) → V) where
  H := Sesqui.diagonal B.H _
  symm := Sesqui.diagonal_symm _ B.symm
  pos x hx := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    rw [Sesqui.diagonal_apply,Complex.re_sum]
    exact sum_pos' (fun j _ ↦ B.nonneg _) ⟨i,mem_univ _,B.pos _ hi⟩

/-- The j-th component is the contraction with the j-th column. -/
def coupled (X : Fin (d+1) → Fin (d+1) → End ℂ V) : End ℂ (Fin (d+1) → V) where
  toFun v j := ∑ i, X i j (v i)
  map_add' v w := by ext; simp [sum_add_distrib]
  map_smul' c v := by ext; simp [smul_sum]

theorem coupled_apply (v : Fin (d+1) → V) (j : Fin (d+1)) :
    coupled X v j = ∑ i, X i j (v i) := rfl

theorem CompactAction.coupled_self (h : CompactAction X B) (v w : Fin (d+1) → V) :
    (B.copies d).H (coupled X v) w = (B.copies d).H v (coupled X w) := by
  simp only [Metric.copies,Sesqui.diagonal_apply,coupled_apply,map_sum,LinearMap.sum_apply,h.adj]
  rw [sum_comm]

theorem CompactAction.coupled_span (h : CompactAction X B)
    [FiniteDimensional ℂ S] (hs : Stable X S)
    (T : Submodule ℂ (Fin (d+1) → V))
    (he : ∀ v : Fin (d+1) → V, (∀ i, v i ∈ S) → ∀ a : ℂ, coupled X v = a • v → v ∈ T) :
    ∀ v : Fin (d+1) → V, (∀ i, v i ∈ S) → v ∈ T := by
  let L := Compact.copies (Fin (d+1)) S
  let e : L →ₗ[ℂ] (Fin (d+1) → S) :=
    { toFun v i := ⟨v.val i,v.property i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let := FiniteDimensional.of_injective e (fun x y he ↦
    Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun he i)))
  exact fun v hv ↦ (B.copies d).span L (coupled X)
    (fun _ hx j ↦ by rw [coupled_apply]; exact S.sum_mem fun i _ ↦ hs i j _ (hx i)) h.coupled_self T
    (fun b u hu hh ↦ he u hu b hh) (show v ∈ L from hv)

end Upq.Angular.Cone
end
