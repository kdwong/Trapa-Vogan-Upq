import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

namespace ClassicalFPP

variable {k U V W : Type*} [Field k]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Only injectivity on the image of the first map is needed to preserve rank. -/
theorem finrank_range_comp_of_injOn (B : U →ₗ[k] V) (C : V →ₗ[k] W)
    (hC : Set.InjOn C (LinearMap.range B)) :
    Module.finrank k (LinearMap.range (C.comp B)) = Module.finrank k (LinearMap.range B) := by
  have hk : LinearMap.ker (C.comp B) = LinearMap.ker B := by
    ext u
    constructor
    · intro h
      exact hC ⟨u, rfl⟩ (Submodule.zero_mem _) (by simpa using h)
    · intro h
      change C (B u) = 0
      rw [LinearMap.mem_ker.mp h, map_zero]
  have hB := B.finrank_range_add_finrank_ker
  have hCB := (C.comp B).finrank_range_add_finrank_ker
  rw [hk] at hCB
  omega

/-- The restricted-injectivity version of the matrix rank identity. -/
theorem rank_mul_of_injOn {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (B : Matrix m n k) (C : Matrix l m k)
    (hC : Set.InjOn C.mulVec (LinearMap.range B.mulVecLin)) : (C * B).rank = B.rank := by
  rw [Matrix.rank, Matrix.rank, Matrix.mulVecLin_mul]
  exact finrank_range_comp_of_injOn B.mulVecLin C.mulVecLin hC

end ClassicalFPP
