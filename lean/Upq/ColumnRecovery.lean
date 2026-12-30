import Upq.JointCovectors
import Upq.PositiveCover

/-! # Descent to the first column of the two lowering maps -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V U : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [FiniteDimensional ℂ U]

theorem recover_factor {G M J : Module.End ℂ U} (hg : G.IsSymmetric)
    (hp : (G*M).IsPositive) (hk : ker (G*M) ≤ ker G)
    (hj : ∀ x, J x = 0 → G x = 0)
    (hs : ∀ s : ℝ, 0 < s → ∀ x, J (M x + (s:ℂ) • x) = 0 → J x = 0) :
    G.IsPositive := by
  apply positive_of_cover hp hg hk
  intro s hpos x
  let F := M + (s:ℂ)⁻¹ • (1 : Module.End ℂ U)
  have he (y) (_ : y ∈ (⊤ : Submodule ℂ U)) (h : J (F y) = 0) : J y = 0 := by
    apply hs s⁻¹ (inv_pos.mpr hpos) y
    rwa [Complex.ofReal_inv]
  obtain ⟨y,_,hy⟩ := solve_modulo (fun u _ ↦ hj u) (fun _ _ ↦ Submodule.mem_top) he
    (x := (s:ℂ)⁻¹ • M x) Submodule.mem_top
  refine ⟨y,?_⟩
  have hn := Complex.ofReal_ne_zero.mpr hpos.ne'
  have h := congrArg (fun z ↦ (s : ℂ) • z) hy
  simp only [F,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    map_add,map_smul,smul_add,smul_inv_smul₀ hn] at h
  rwa [add_comm]

/-- The second column need not be faithful. It suffices to have a map $J$
on the first column controlling the strictly positive shifts of $M$. -/
theorem recover_column {H P K : Module.End ℂ V} {d : U →ₗ[ℂ] V} {M J : Module.End ℂ U}
    (hh : H.IsSymmetric) (hk : (H*K).IsSymmetric) (hp : (H*P).IsPositive)
    (hj : NoJointCovector K P) (hd : ∀ x, K (d x) = d x)
    (he : ∀ x, adjoint d (H (P (d x))) = adjoint d (H (d (M x))))
    (hz : ∀ x, J x = 0 → J (M x) = 0 ∧ H (P (d x)) = H (d (M x)))
    (hs : ∀ s : ℝ, 0 < s → ∀ x, J (M x + (s:ℂ) • x) = 0 → J x = 0) :
    (adjoint d ∘ₗ H ∘ₗ d).IsPositive := by
  let G := adjoint d ∘ₗ H ∘ₗ d
  have hG : G*M = adjoint d ∘ₗ (H*P) ∘ₗ d := LinearMap.ext fun x ↦ (he x).symm
  have h₀ : (G*M).IsPositive := hG.symm ▸ hp.adjoint_conj d
  apply recover_factor (hh.adjoint_conj d) h₀ _ _ hs
  · intro x hx
    rw [hG,mem_ker] at hx
    have hx' : H (P (d x)) = 0 := by
      apply null hp
      rw [Module.End.mul_apply,← adjoint_inner_left d x (H (P (d x))), show adjoint d (H (P (d x))) = 0 from hx,
        inner_zero_left,Complex.zero_re]
    have h : H (d x) = 0 := hj.zero
      (by rw [adjoint_compatible hh hk,hd])
      (c := 0) (by rw [adjoint_compatible hh hp.1,hx',zero_smul])
    rw [mem_ker,comp_apply,comp_apply,h,map_zero]
  · intro x hx
    have h : H (d x) = 0 := hj.image hh hk hp.1 hd (ker J)
      (fun y hy ↦ ⟨M y,(hz y hy).1,(hz y hy).2⟩) x hx
    rw [comp_apply,comp_apply,h,map_zero]

end Upq.Hermitian
