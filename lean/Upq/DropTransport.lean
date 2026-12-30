import Upq.DropForms

/-! # Transport of the form identity through compact maps and the free auxiliary position -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular.Order
open Space
variable {n : ℕ} {A B : Order n} {D R : Rows} {L M : Space n} {j : Fin n}
namespace Drop
variable {S : Drop A B j} {x y : L.Bundle} {v w : L.V}

theorem compare_map (hl : L.Rational) (hm : M.Rational)
    (f : L.V →ₗ[ℂ] M.V) (hf : ∀ i j v, M.E i j (f v) = f (L.E i j v))
    (hv : v ∈ S.compareSpace L) : f v ∈ S.compareSpace M := by
  obtain ⟨x,hx,he⟩ := hv
  refine ⟨L.tensorMap M f x,hx.map hl hm f hf,?_⟩
  intro y w h
  have hd := hl.adjoint_equiv hm hf
  have ht (p : M.Bundle) :
      ⟪p,L.tensorMap M f x⟫_ℂ = ⟪M.tensorMap L (adjoint f) p,x⟫_ℂ := by
    rw [M.bundle_inner,L.bundle_inner]
    exact sum_congr rfl fun i _ ↦ (adjoint_inner_left f (L.component i x) (M.component i p)).symm
  rw [ht,← opposition_map hm.defining hl.defining _ (tensor_equiv _ hd),
    ← tensor_adjugate A M L _ hd,he _ _ (h.map hm hl _ hd),
    opposition_map hm hl _ hd,adjoint_inner_left]

theorem compare_scaled (ha : A.Presents D) (hb : B.Presents R)
    (hl : L.Rational) (hx : x ∈ S.compareSpace L.defining) (z : ℝ) :
    ((z:ℂ)-S.v j) • B.P L z x ∈ S.compareSpace L.defining := by
  obtain ⟨p,hp,he⟩ := hx
  refine ⟨A.liftStep L (S.v j) z p,hp.step ha hl z,?_⟩
  intro q y h
  rw [← liftStep_adjoint ha hl h.source hp.source,he _ _ (h.step ha hl z),
    map_smul,inner_smul_left,inner_smul_right,map_sub,Complex.conj_ofReal,map_intCast,
    polynomial_adjoint hb hl h.target hp.target]

end Drop
end Upq.Angular.Order
