import ClassicalFPP.RelativeLieChain
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.BigOperators.Fin

noncomputable section

namespace ClassicalFPP.LieCochain

open Set.powersetCard

variable {W : Type*} {m n : ℕ}

private theorem update_append_left (a : Fin m → W) (b : Fin n → W) (i : Fin m) (z : W) :
    Function.update (Fin.append a b) (i.castAdd n) z = Fin.append (Function.update a i z) b := by
  funext k
  refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) k
  · by_cases h : l = i
    · subst l
      simp
    · have he : l.castAdd n ≠ i.castAdd n := fun e ↦ h (Fin.ext (congrArg (fun k : Fin (m + n) ↦ k.val) e))
      simp [Function.update_of_ne, h, he]
  · have he : l.natAdd m ≠ i.castAdd n := by
      intro e
      have h := congrArg Fin.val e
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h
      omega
    simp [Function.update_of_ne, he]

/-- Updating an argument in the second block of an appended tuple. -/
theorem update_append_right (a : Fin m → W) (b : Fin n → W) (i : Fin n) (z : W) :
    Function.update (Fin.append a b) (i.natAdd m) z = Fin.append a (Function.update b i z) := by
  funext k
  refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) k
  · have he : l.castAdd n ≠ i.natAdd m := by
      intro e
      have h := congrArg Fin.val e
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h
      omega
    simp [Function.update_of_ne, he]
  · by_cases h : l = i
    · subst l
      simp
    · have he : l.natAdd m ≠ i.natAdd m := by
        intro e
        have hv := congrArg Fin.val e
        simp only [Fin.val_natAdd] at hv
        exact h (Fin.ext (Nat.add_left_cancel hv))
      simp [Function.update_of_ne, h, he]

variable [AddCommGroup W] [Module ℂ W]

/-- The induced infinitesimal exterior action is a derivation of exterior multiplication. -/
theorem exteriorAction_wedgeProduct (D : Module.End ℂ W) (x : ⋀[ℂ]^m W) (y : ⋀[ℂ]^n W) :
    exteriorAction D (m + n) (wedgeProduct x y) =
      wedgeProduct (exteriorAction D m x) y + wedgeProduct x (exteriorAction D n y) := by
  let w := wedgeProduct (F := ℂ) (W := W) (j := m) (k := n)
  let F := w.compr₂ (exteriorAction D (m + n))
  let G := w.comp (exteriorAction D m) + w.compl₁₂ LinearMap.id (exteriorAction D n)
  have h : F = G := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ m W)
    rintro _ ⟨a, rfl⟩
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ n W)
    rintro _ ⟨b, rfl⟩
    change exteriorAction D (m + n) (wedgeProduct (exteriorPower.ιMulti ℂ m a)
      (exteriorPower.ιMulti ℂ n b)) =
      wedgeProduct (exteriorAction D m (exteriorPower.ιMulti ℂ m a)) (exteriorPower.ιMulti ℂ n b) +
      wedgeProduct (exteriorPower.ιMulti ℂ m a) (exteriorAction D n (exteriorPower.ιMulti ℂ n b))
    have hw (a : Fin m → W) (b : Fin n → W) :
        wedgeProduct (exteriorPower.ιMulti ℂ m a) (exteriorPower.ιMulti ℂ n b) =
          exteriorPower.ιMulti ℂ (m + n) (Fin.append a b) := by
      apply Subtype.ext
      exact ExteriorAlgebra.ιMulti_mul_ιMulti (R := ℂ) a b
    rw [hw, exteriorAction_apply, Fin.sum_univ_add, exteriorAction_apply, exteriorAction_apply]
    simp only [Fin.append_left, Fin.append_right, update_append_left, update_append_right,
      map_sum, LinearMap.sum_apply, hw]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The induced action on the exterior product of a full ordered basis is multiplication by trace. -/
theorem exteriorAction_basisFrame (D : Module.End ℂ W) (b : Module.Basis (Fin n) ℂ W) :
    exteriorAction D n (exteriorPower.ιMulti ℂ n b) =
      LinearMap.trace ℂ W D • exteriorPower.ιMulti ℂ n b := by
  let w := exteriorPower.ιMulti ℂ n (M := W)
  rw [exteriorAction_apply, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  change w (Function.update (fun j ↦ b j) i (D (b i))) =
    LinearMap.toMatrix b b D i i • w b
  rw [LinearMap.toMatrix_apply]
  calc
    _ = w (Function.update (fun j ↦ b j) i (∑ j, b.repr (D (b i)) j • b j)) :=
      congrArg (fun x ↦ w (Function.update (fun j ↦ b j) i x)) (b.sum_repr (D (b i))).symm
    _ = _ := by
      rw [w.map_update_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [w.map_update_smul, Function.update_eq_self]
      · intro j _ hj
        rw [w.map_update_smul, w.map_update_self _ hj.symm, smul_zero]

variable [FiniteDimensional ℂ W]

/-- The infinitesimal action on the top exterior power is the trace character. -/
theorem topExteriorAction_eq_trace (D : Module.End ℂ W) (x : ⋀[ℂ]^(Module.finrank ℂ W) W) :
    exteriorAction D (Module.finrank ℂ W) x = LinearMap.trace ℂ W D • x := by
  let d := Module.finrank ℂ W
  let b := Module.finBasis ℂ W
  have h : exteriorAction D d = (LinearMap.trace ℂ W D) • LinearMap.id := by
    apply (b.exteriorPower d).ext
    intro s
    let i := ofFinEmbEquiv.symm s
    let e := Equiv.ofBijective (i : Fin d → Fin d)
      ⟨i.injective, Finite.surjective_of_injective i.injective⟩
    let c := b.reindex e.symm
    have hc : (fun j ↦ c j) = fun j ↦ b (i j) := by
      funext j
      simp only [c, Module.Basis.reindex_apply, Equiv.symm_symm]
      rfl
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    change exteriorAction D d (exteriorPower.ιMulti ℂ d (fun j ↦ b (i j))) =
      LinearMap.trace ℂ W D • exteriorPower.ιMulti ℂ d (fun j ↦ b (i j))
    rw [← hc]
    exact exteriorAction_basisFrame D c
  exact LinearMap.congr_fun h x

/-- The trace gives the infinitesimal determinant twist of the complementary exterior pairing. -/
theorem exteriorVolumePair_trace (hm : Module.finrank ℂ W = m + n) (D : Module.End ℂ W)
    (ω : Module.Dual ℂ (⋀[ℂ]^(m + n) W)) (x : ⋀[ℂ]^m W) (y : ⋀[ℂ]^n W) :
    ω (wedgeProduct (exteriorAction D m x) y) + ω (wedgeProduct x (exteriorAction D n y)) =
      LinearMap.trace ℂ W D * ω (wedgeProduct x y) := by
  have h := topExteriorAction_eq_trace (W := W) D
  rw [hm] at h
  rw [← map_add, ← exteriorAction_wedgeProduct, h, map_smul, smul_eq_mul]

end ClassicalFPP.LieCochain
