import SharedGK.Modules.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Powerset

noncomputable section

namespace ClassicalFPP

open Set Set.powersetCard

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {j k : ℕ}

/-- Exterior multiplication in degrees whose sum is the dimension of the vector space. -/
def wedgeProduct : (⋀[F]^j W) →ₗ[F] (⋀[F]^k W) →ₗ[F] (⋀[F]^(j + k) W) :=
  DirectSum.gMulLHom F (fun n : ℕ ↦ ⋀[F]^n W)

@[simp] theorem wedgeProduct_coe (x : ⋀[F]^j W) (y : ⋀[F]^k W) :
    (wedgeProduct x y : ExteriorAlgebra F W) = (x : ExteriorAlgebra F W) * y := rfl

variable {V : Type*} [AddCommGroup V] [Module F V]

private theorem exteriorPowerMap_coe (n : ℕ) (f : W →ₗ[F] V) (x : ⋀[F]^n W) :
    (exteriorPower.map n f x : ExteriorAlgebra F V) =
      ExteriorAlgebra.map f (x : ExteriorAlgebra F W) := by
  have h : (⋀[F]^n V).subtype.comp (exteriorPower.map n f) =
      (ExteriorAlgebra.map f).toLinearMap.comp (⋀[F]^n W).subtype := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      exteriorPower.map_apply_ιMulti, Submodule.subtype_apply, exteriorPower.ιMulti_apply_coe,
      AlgHom.toLinearMap_apply, ExteriorAlgebra.map_apply_ιMulti]
  exact LinearMap.congr_fun h x

/-- Exterior multiplication commutes with every linear map. -/
theorem wedgeProduct_natural (f : W →ₗ[F] V) (x : ⋀[F]^j W) (y : ⋀[F]^k W) :
    exteriorPower.map (j + k) f (wedgeProduct x y) =
      wedgeProduct (exteriorPower.map j f x) (exteriorPower.map k f y) := by
  apply Subtype.ext
  simp only [exteriorPowerMap_coe, wedgeProduct_coe, map_mul]


/-- Exterior multiplication evaluated by a top-degree linear form. -/
def exteriorVolumePair (ω : Module.Dual F (⋀[F]^(j + k) W)) :
    (⋀[F]^j W) →ₗ[F] Module.Dual F (⋀[F]^k W) :=
  wedgeProduct.compr₂ ω

@[simp] theorem exteriorVolumePair_apply (ω : Module.Dual F (⋀[F]^(j + k) W))
    (x : ⋀[F]^j W) (y : ⋀[F]^k W) :
    exteriorVolumePair ω x y = ω (wedgeProduct x y) := rfl

variable [FiniteDimensional F W]

private theorem exteriorVolumePair_injective (hm : Module.finrank F W = j + k)
    (ω : Module.Dual F (⋀[F]^(j + k) W)) (hω : ω ≠ 0) :
    Function.Injective (exteriorVolumePair ω) := by
  classical
  let I := Fin (Module.finrank F W)
  let b := Module.finBasis F W
  let B := b.exteriorPower j
  have hcard : Fintype.card I = j + k := (Fintype.card_fin _).trans hm
  have top_unique (s t : powersetCard I (j + k)) : s = t := by
    have hu (u : powersetCard I (j + k)) : u.val = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_univ, hcard]
        exact (show u.val.card = j + k from u.property).ge)
    exact Subtype.ext ((hu s).trans (hu t).symm)
  have htop (s : powersetCard I (j + k)) : ω (b.exteriorPower (j + k) s) ≠ 0 := by
    intro hz
    apply hω
    apply (b.exteriorPower (j + k)).ext
    intro t
    rw [top_unique t s, hz, LinearMap.zero_apply]
  apply (injective_iff_map_eq_zero (exteriorVolumePair ω)).mpr
  intro x hx
  apply B.repr.injective
  rw [map_zero]
  ext s
  change B.repr x s = 0
  let t : powersetCard I k := ⟨s.valᶜ, by
    change (s.valᶜ).card = k
    rw [Finset.card_compl, hcard, show s.val.card = j from s.property, Nat.add_sub_cancel_left]⟩
  let ev := (exteriorVolumePair ω).flip (b.exteriorPower k t)
  have hdiag : ev (B s) ≠ 0 := by
    have hd : Disjoint s.val t.val := disjoint_compl_right
    have hw : wedgeProduct (B s) (b.exteriorPower k t) =
        (permOfDisjoint hd).sign • b.exteriorPower (j + k) (disjUnion hd) := by
      apply Subtype.ext
      change (B s : ExteriorAlgebra F W) * (b.exteriorPower k t : ExteriorAlgebra F W) =
        (permOfDisjoint hd).sign • (b.exteriorPower (j + k) (disjUnion hd) : ExteriorAlgebra F W)
      change (b.exteriorPower j s : ExteriorAlgebra F W) * _ = _
      rw [← ExteriorAlgebra.basis_eq_coe_basis, ← ExteriorAlgebra.basis_eq_coe_basis,
        ← ExteriorAlgebra.basis_eq_coe_basis]
      exact ExteriorAlgebra.basis_mul_of_disjoint b s t hd
    change ω (wedgeProduct (B s) (b.exteriorPower k t)) ≠ 0
    rw [hw, Units.smul_def, map_zsmul, ← Units.smul_def]
    exact (smul_ne_zero_iff_ne (permOfDisjoint hd).sign).mpr (htop _)
  have hoff (u : powersetCard I j) (hu : u ≠ s) : ev (B u) = 0 := by
    have hd : ¬ Disjoint u.val t.val := by
      intro h
      apply hu
      apply Subtype.ext
      exact Finset.eq_of_subset_of_card_le (disjoint_compl_right_iff.mp h)
        ((show s.val.card = j from s.property).trans
          (show u.val.card = j from u.property).symm).le
    have hw : wedgeProduct (B u) (b.exteriorPower k t) = 0 := by
      apply Subtype.ext
      change (b.exteriorPower j u : ExteriorAlgebra F W) *
        (b.exteriorPower k t : ExteriorAlgebra F W) = 0
      rw [← ExteriorAlgebra.basis_eq_coe_basis, ← ExteriorAlgebra.basis_eq_coe_basis]
      exact ExteriorAlgebra.basis_mul_of_not_disjoint b u t hd
    change ω (wedgeProduct (B u) (b.exteriorPower k t)) = 0
    rw [hw, map_zero]
  have h : ev x = 0 := LinearMap.congr_fun hx (b.exteriorPower k t)
  rw [← B.sum_repr x, map_sum] at h
  simp only [map_smul] at h
  rw [Finset.sum_eq_single s (fun u _ hu ↦ by rw [hoff u hu, smul_zero]) (by simp)] at h
  exact (smul_eq_zero.mp h).resolve_right hdiag

/-- A nonzero linear form on the top exterior power gives a perfect pairing in complementary degrees. -/
def exteriorVolumeDuality (hm : Module.finrank F W = j + k)
    (ω : Module.Dual F (⋀[F]^(j + k) W)) (hω : ω ≠ 0) :
    (⋀[F]^j W) ≃ₗ[F] Module.Dual F (⋀[F]^k W) := by
  classical
  let b := Module.finBasis F W
  letI : FiniteDimensional F (⋀[F]^j W) := Module.Finite.of_basis (b.exteriorPower j)
  letI : FiniteDimensional F (⋀[F]^k W) := Module.Finite.of_basis (b.exteriorPower k)
  have hdim : Module.finrank F (⋀[F]^j W) = Module.finrank F (Module.Dual F (⋀[F]^k W)) := by
    rw [Subspace.dual_finrank_eq, exteriorPower.finrank_eq, exteriorPower.finrank_eq]
    exact Nat.choose_symm_of_eq_add hm
  refine LinearEquiv.ofBijective (exteriorVolumePair ω) ⟨exteriorVolumePair_injective hm ω hω, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (exteriorVolumePair_injective hm ω hω)

open scoped TensorProduct

/-- Contraction by exterior multiplication, with the dual of the determinant line as a factor. -/
def exteriorDeterminantMap :
    (⋀[F]^j W) ⊗[F] Module.Dual F (⋀[F]^(j + k) W) →ₗ[F] Module.Dual F (⋀[F]^k W) :=
  let L : Module.Dual F (⋀[F]^(j + k) W) →ₗ[F] (⋀[F]^j W) →ₗ[F] Module.Dual F (⋀[F]^k W) :=
    { toFun := exteriorVolumePair
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl }
  TensorProduct.lift L.flip

omit [FiniteDimensional F W] in
@[simp] theorem exteriorDeterminantMap_tmul (x : ⋀[F]^j W)
    (ω : Module.Dual F (⋀[F]^(j + k) W)) (y : ⋀[F]^k W) :
    exteriorDeterminantMap (x ⊗ₜ[F] ω) y = ω (wedgeProduct x y) := rfl

/-- The determinant-twisted identification of complementary exterior powers. -/
def exteriorDeterminantDuality (hm : Module.finrank F W = j + k) :
    (⋀[F]^j W) ⊗[F] Module.Dual F (⋀[F]^(j + k) W) ≃ₗ[F] Module.Dual F (⋀[F]^k W) := by
  classical
  letI : FiniteDimensional F (⋀[F]^(j + k) W) :=
    Module.Finite.of_basis ((Module.finBasis F W).exteriorPower (j + k))
  have hdim : Module.finrank F F = Module.finrank F (Module.Dual F (⋀[F]^(j + k) W)) := by
    rw [Module.finrank_self, Subspace.dual_finrank_eq, exteriorPower.finrank_eq, hm, Nat.choose_self]
  have hpos : 0 < Module.finrank F (Module.Dual F (⋀[F]^(j + k) W)) := by
    rw [← hdim, Module.finrank_self]
    decide
  let hex := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let ω := hex.choose
  have hω : ω ≠ 0 := hex.choose_spec
  let P := LinearMap.toSpanSingleton F (Module.Dual F (⋀[F]^(j + k) W)) ω
  have hinj : Function.Injective P := (injective_iff_map_eq_zero P).mpr fun a ha ↦
    (smul_eq_zero.mp (show a • ω = 0 from ha)).resolve_right hω
  let L := LinearEquiv.ofBijective P
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let E := (TensorProduct.rid F (⋀[F]^j W)).symm.trans
    (TensorProduct.congr (LinearEquiv.refl F (⋀[F]^j W)) L)
  let V := exteriorVolumeDuality hm ω hω
  have hEq : exteriorDeterminantMap = (E.symm.trans V).toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := E.surjective x
    have hE : E y = y ⊗ₜ[F] ω := by
      change TensorProduct.congr (LinearEquiv.refl F (⋀[F]^j W)) L
        ((TensorProduct.rid F (⋀[F]^j W)).symm y) = _
      rw [TensorProduct.rid_symm_apply, TensorProduct.congr_tmul]
      change y ⊗ₜ[F] (P 1) = _
      rw [LinearMap.toSpanSingleton_apply_one]
    change exteriorDeterminantMap (E y) = V (E.symm (E y))
    rw [E.symm_apply_apply, hE]
    rfl
  exact LinearEquiv.ofBijective exteriorDeterminantMap (hEq.symm ▸ (E.symm.trans V).bijective)

@[simp] theorem exteriorDeterminantDuality_tmul (hm : Module.finrank F W = j + k)
    (x : ⋀[F]^j W) (ω : Module.Dual F (⋀[F]^(j + k) W)) (y : ⋀[F]^k W) :
    exteriorDeterminantDuality hm (x ⊗ₜ[F] ω) y = ω (wedgeProduct x y) := rfl


variable {C U : Type*} [AddCommGroup C] [Module F C] [AddCommGroup U] [Module F U]

/-- The determinant-twisted comparison of the exterior terms in complementary degrees. -/
def compactDualityExteriorTerm (hm : Module.finrank F W = j + k) :
    C ⊗[F] (((⋀[F]^j W) ⊗[F] Module.Dual F (⋀[F]^(j + k) W)) ⊗[F] U) ≃ₗ[F]
      C ⊗[F] ((⋀[F]^k W) →ₗ[F] U) := by
  classical
  letI : FiniteDimensional F (⋀[F]^k W) :=
    Module.Finite.of_basis ((Module.finBasis F W).exteriorPower k)
  exact TensorProduct.congr (LinearEquiv.refl F C)
    ((TensorProduct.congr (exteriorDeterminantDuality hm) (LinearEquiv.refl F U)).trans
      (dualTensorHomEquiv F (⋀[F]^k W) U))

/-- Applying a functional in the first factor evaluates the complementary exterior pairing. -/
theorem compactDualityExteriorTerm_eval (hm : Module.finrank F W = j + k)
    (a : C) (x : ⋀[F]^j W) (ω : Module.Dual F (⋀[F]^(j + k) W)) (v : U)
    (f : Module.Dual F C) (y : ⋀[F]^k W) :
    (TensorProduct.lid F ((⋀[F]^k W) →ₗ[F] U)
      (f.rTensor _ (compactDualityExteriorTerm hm (a ⊗ₜ[F] ((x ⊗ₜ[F] ω) ⊗ₜ[F] v))))) y =
        f a • ω (wedgeProduct x y) • v := by
  simp only [compactDualityExteriorTerm, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    dualTensorHomEquiv, LinearEquiv.ofBijective_apply, LinearMap.smul_apply, dualTensorHom_apply,
    exteriorDeterminantDuality_tmul]


end ClassicalFPP
