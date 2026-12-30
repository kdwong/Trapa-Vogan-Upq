import SharedGK.Modules.Basic
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Annihilator duality for finite-dimensional Lie modules. -/

noncomputable section

namespace ClassicalFPP.SectionFive

variable {k g V : Type*} [Field k] [LieRing g] [LieAlgebra k g]
  [AddCommGroup V] [Module k V] [LieRingModule g V] [LieModule k g V]

def lieDualAnnihilator (N : LieSubmodule k g V) : LieSubmodule k g (Module.Dual k V) :=
  { N.toSubmodule.dualAnnihilator with
    lie_mem := by
      intro X φ hφ
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro v hv
      simp only [Module.Dual.lie_apply]
      exact neg_eq_zero.mpr ((Submodule.mem_dualAnnihilator _).mp hφ _ (N.lie_mem hv)) }

def lieDualCoannihilator (N : LieSubmodule k g (Module.Dual k V)) : LieSubmodule k g V :=
  { N.toSubmodule.dualCoannihilator with
    lie_mem := by
      intro X v hv
      apply (Submodule.mem_dualCoannihilator _).mpr
      intro φ hφ
      have he := (Submodule.mem_dualCoannihilator _).mp hv _ (N.lie_mem hφ : ⁅X, φ⁆ ∈ N)
      exact neg_eq_zero.mp he }

def lieDualAnnihilatorEquiv [FiniteDimensional k V] :
    LieSubmodule k g V ≃o (LieSubmodule k g (Module.Dual k V))ᵒᵈ where
  toFun := lieDualAnnihilator
  invFun := lieDualCoannihilator
  left_inv N := LieSubmodule.toSubmodule_injective Subspace.dualAnnihilator_dualCoannihilator_eq
  right_inv N := LieSubmodule.toSubmodule_injective Subspace.dualCoannihilator_dualAnnihilator_eq
  map_rel_iff' := Subspace.dualAnnihilator_le_dualAnnihilator_iff

theorem dual_lie_irreducible [FiniteDimensional k V] [LieModule.IsIrreducible k g V] :
    LieModule.IsIrreducible k g (Module.Dual k V) := by
  haveI : IsSimpleOrder ((LieSubmodule k g (Module.Dual k V))ᵒᵈ) :=
    (lieDualAnnihilatorEquiv (g := g) (V := V)).symm.isSimpleOrder
  exact isSimpleOrder_iff_isSimpleOrder_orderDual.mpr inferInstance

theorem equiv_dual_of_surjective
    {A Q : Type*} [Ring A] [Algebra k A] [AddCommGroup Q] [Module k Q] [Module A Q]
    [Module A (Module.Dual k V)] [IsScalarTower k A Q] [IsScalarTower k A (Module.Dual k V)]
    [Module.Finite k V] (E : Q ≃ₗ[k] V) (f : Q →ₗ[A] Module.Dual k V) (hf : Function.Surjective f) :
    ∃ e : Q ≃ₗ[A] Module.Dual k V, ∀ x, e x = f x := by
  letI : Module.Finite k Q := Module.Finite.of_injective E.toLinearMap E.injective
  have hd : Module.finrank k Q = Module.finrank k (Module.Dual k V) :=
    E.finrank_eq.trans Subspace.dual_finrank_eq.symm
  have hinj := ((f.restrictScalars k).injective_iff_surjective_of_finrank_eq_finrank hd).mpr hf
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hf⟩, fun _ ↦ rfl⟩

end ClassicalFPP.SectionFive
