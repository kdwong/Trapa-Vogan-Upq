import AlgebraicFPP.HighestGradeLine

/-! Contraction on the maximal eigenspace of a compact grading. -/
noncomputable section
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 480000
namespace ClassicalFPP
namespace HighestGrade
variable {E V W : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {T : Module.End ℂ V} {t : ℂ} {v : V}

/-- A normalized functional on the maximal line, extended by zero on
every eigenspace of smaller real grade. -/
def IsDual (T : Module.End ℂ V) (t : ℂ) (v : V) (φ : Module.Dual ℂ V) : Prop :=
  φ v = 1 ∧ ∀ z : ℂ, z.re < t.re → ∀ y, T y = z • y → φ y = 0

/-- Any map which annihilates the lower grades and is nonzero on the
maximal line is given by one such functional. -/
theorem factor (h : HighestGrade T t v)
    (f : V →ₗ[ℂ] W) (hv : f v ≠ 0)
    (hf : ∀ z : ℂ, z.re < t.re → ∀ y, T y = z • y → f y = 0) :
    ∃ φ : Module.Dual ℂ V, IsDual T t v φ ∧ ∀ y, f y = φ y • f v := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let φ := l.comp f
  have hφ : IsDual T t v φ := by
    refine ⟨hl,fun z hz y hy ↦ ?_⟩
    exact (congrArg l (hf z hz y hy)).trans (map_zero _)
  refine ⟨φ,hφ,?_⟩
  let S := LinearMap.ker (f - φ.smulRight (f v))
  have hS : ∀ y, y ∈ S := by
    apply h.2
    · exact LinearMap.mem_ker.mpr (show f v - φ v • f v = 0 by rw [hφ.1,one_smul,sub_self])
    intro z hz y hy
    exact LinearMap.mem_ker.mpr (show f y - φ y • f v = 0 by
      rw [hf z hz y hy,hφ.2 z hz y hy,zero_smul,sub_self])
  exact fun y ↦ sub_eq_zero.mp (LinearMap.mem_ker.mp (hS y))

/-- Contraction in the first factor, characterized by
$x\otimes e\mapsto \varphi(x)e$. -/
def contract (φ : Module.Dual ℂ V) : V ⊗[ℂ] E →ₗ[ℂ] E :=
  TensorProduct.lift ((LinearMap.lsmul ℂ E).comp φ)

@[simp] theorem contract_tmul (φ : Module.Dual ℂ V) (y : V) (u : E) :
    contract φ (y ⊗ₜ[ℂ] u) = φ y • u := rfl

/-- Evaluation of a tensor acting through a map supported on the maximal line. -/
theorem contract_evaluation (a : E →ₗ[ℂ] Module.End ℂ W)
    (f : V →ₗ[ℂ] W) (φ : Module.Dual ℂ V) (hf : ∀ y, f y = φ y • f v)
    (b : V ⊗[ℂ] E) :
    TensorProduct.lift (a.flip ∘ₗ f) b = a (contract φ b) (f v) := by
  induction b using TensorProduct.induction_on with
  | zero => simp
  | tmul y u =>
    change a u (f y) = a (φ y • u) (f v)
    rw [hf y,map_smul,map_smul]
    rfl
  | add x y hx hy => rw [map_add,hx,hy,map_add,map_add,LinearMap.add_apply]

end HighestGrade

end ClassicalFPP
