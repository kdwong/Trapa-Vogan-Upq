import ClassicalFPP.ExteriorLieAction

noncomputable section

namespace ClassicalFPP.LieCochain

open AlternatingMap

attribute [local instance 100] LieRing.ofAssociativeRing

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {n : ℕ}

/-- Exterior multiplication on the left by a vector. -/
def exteriorInsertion (x : W) (n : ℕ) : (⋀[ℂ]^n W) →ₗ[ℂ] ⋀[ℂ]^(n + 1) W :=
  exteriorPower.alternatingMapLinearEquiv ((exteriorPower.ιMulti ℂ (n + 1)).curryLeft x)

@[simp] theorem exteriorInsertion_apply (x : W) (v : Fin n → W) :
    exteriorInsertion x n (exteriorPower.ιMulti ℂ n v) =
      exteriorPower.ιMulti ℂ (n + 1) (Matrix.vecCons x v) := by
  rw [exteriorInsertion, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, curryLeft_apply_apply]

/-- Interior multiplication by a linear form on the exterior space. -/
def exteriorContraction (f : W →ₗ[ℂ] ℂ) (n : ℕ) : (⋀[ℂ]^(n + 1) W) →ₗ[ℂ] ⋀[ℂ]^n W :=
  exteriorPower.alternatingMapLinearEquiv
    (alternatizeUncurryFin (f.smulRight (exteriorPower.ιMulti ℂ n)))

theorem exteriorContraction_apply (f : W →ₗ[ℂ] ℂ) (v : Fin (n + 1) → W) :
    exteriorContraction f n (exteriorPower.ιMulti ℂ (n + 1) v) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (f (v i) • exteriorPower.ιMulti ℂ n (i.removeNth v)) := by
  rw [exteriorContraction, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, alternatizeUncurryFin_apply]
  rfl

theorem exteriorContraction_insertion_zero (f : W →ₗ[ℂ] ℂ) (x : W) (z : ⋀[ℂ]^0 W) :
    exteriorContraction f 0 (exteriorInsertion x 0 z) = f x • z := by
  have h : (exteriorContraction f 0).comp (exteriorInsertion x 0) =
      f x • (LinearMap.id : Module.End ℂ (⋀[ℂ]^0 W)) := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ 0 W)
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.comp_apply, exteriorInsertion_apply, exteriorContraction_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
      Fin.tail_vecCons, Finset.univ_eq_empty, Finset.sum_empty, add_zero, LinearMap.smul_apply,
      LinearMap.id_apply]
  exact LinearMap.congr_fun h z

/-- Contraction and exterior insertion anticommute up to evaluation of the form on the vector. -/
theorem exteriorContraction_insertion (f : W →ₗ[ℂ] ℂ) (x : W) (z : ⋀[ℂ]^(n + 1) W) :
    exteriorContraction f (n + 1) (exteriorInsertion x (n + 1) z) =
      f x • z - exteriorInsertion x n (exteriorContraction f n z) := by
  have h : (exteriorContraction f (n + 1)).comp (exteriorInsertion x (n + 1)) =
      f x • LinearMap.id - (exteriorInsertion x n).comp (exteriorContraction f n) := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ (n + 1) W)
    rintro _ ⟨v, rfl⟩
    have hcons (i : Fin (n + 1)) :
        i.succ.removeNth (Matrix.vecCons x v) = Matrix.vecCons x (i.removeNth v) :=
      Fin.cons_comp_succ_succAbove x v i
    rw [LinearMap.comp_apply, exteriorInsertion_apply, exteriorContraction_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero, Fin.removeNth_zero,
      Fin.tail_vecCons, Fin.val_succ, Matrix.cons_val_succ, hcons, pow_succ, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.comp_apply, exteriorContraction_apply, map_sum, map_zsmul, map_smul,
      exteriorInsertion_apply, sub_eq_add_neg]
  exact LinearMap.congr_fun h z

/-- The exterior action of a rank-one endomorphism is insertion after contraction. -/
theorem exteriorAction_rankOne (f : W →ₗ[ℂ] ℂ) (x : W) (z : ⋀[ℂ]^(n + 1) W) :
    exteriorAction (f.smulRight x) (n + 1) z =
      exteriorInsertion x n (exteriorContraction f n z) := by
  have h : exteriorAction (f.smulRight x) (n + 1) =
      (exteriorInsertion x n).comp (exteriorContraction f n) := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ (n + 1) W)
    rintro _ ⟨v, rfl⟩
    simp only [exteriorAction_apply, LinearMap.smulRight_apply, LinearMap.comp_apply, exteriorContraction_apply,
      AlternatingMap.map_update_smul, map_sum, map_zsmul, map_smul, exteriorInsertion_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm ((-1 : ℤ) ^ (i : ℕ)) (f (v i)), ← (exteriorPower.ιMulti ℂ (n + 1)).map_insertNth,
      Fin.insertNth_removeNth]
  exact LinearMap.congr_fun h z


private theorem exteriorAction_id (z : ⋀[ℂ]^n W) :
    exteriorAction (LinearMap.id : Module.End ℂ W) n z = (n : ℂ) • z := by
  have h : exteriorAction (LinearMap.id : Module.End ℂ W) n =
      (n : ℂ) • (LinearMap.id : Module.End ℂ (⋀[ℂ]^n W)) := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ n W)
    rintro _ ⟨v, rfl⟩
    simp only [exteriorAction_apply, LinearMap.id_apply, Function.update_eq_self,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
  exact LinearMap.congr_fun h z

/-- The sum of insertion after contraction by dual basis elements counts exterior degree. -/
theorem sum_exteriorInsertion_contraction {I : Type*} [Fintype I] (b : Module.Basis I ℂ W)
    (z : ⋀[ℂ]^(n + 1) W) :
    ∑ i, exteriorInsertion (b i) n (exteriorContraction (b.coord i) n z) = ((n + 1 : ℕ) : ℂ) • z := by
  let T (i : I) := (b.coord i).smulRight (b i)
  have hT : ∑ i, T i = LinearMap.id := by
    apply LinearMap.ext
    intro w
    simpa only [T, LinearMap.sum_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      Module.Basis.coord_apply] using b.sum_repr w
  let L : Module.End ℂ W →ₗ[ℂ] Module.End ℂ (⋀[ℂ]^(n + 1) W) :=
    (exteriorActionLieHom (n + 1)).toLinearMap
  calc
    _ = ∑ i, L (T i) z := Finset.sum_congr rfl fun i _ ↦ (exteriorAction_rankOne _ _ _).symm
    _ = L (∑ i, T i) z := by rw [map_sum, LinearMap.sum_apply]
    _ = _ := by
      rw [hT]
      exact exteriorAction_id z

end ClassicalFPP.LieCochain
