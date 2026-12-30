import Upq.Aq.Parabolic

/-! # The defining comodule of a single Levi block -/

noncomputable section
open ClassicalFPP WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped Classical TensorProduct
namespace Upq.Aq
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q m n : ℕ} {I J : Columns} {G : UnitaryPair p q}

namespace Layout
variable (d : Layout J p q) (k : Fin J.length)
abbrev fiber := {i : Fin (p+q) // d.block i = k}

abbrev cut {A : Type} (x : Matrix (Fin (p+q)) (Fin (p+q)) A) :
    Matrix (d.fiber k) (d.fiber k) A := x.submatrix Subtype.val Subtype.val

theorem outside (i : d.fiber k) (j : Fin (p+q)) (h : j ∉ Set.range (Subtype.val : d.fiber k → Fin (p+q))) :
    d.block i.val ≠ d.block j := fun he ↦ h ⟨⟨j,he.symm.trans i.property⟩,rfl⟩

/-- Restriction of the FPP block algebra to one factor with any indexing of its rows. -/
def factorLie {ι : Type} [Fintype ι] [DecidableEq ι] (G : UnitaryPair p q)
    (e : ι → Fin (p+q)) (hi : Function.Injective e)
    (ho : ∀ i j, j ∉ Set.range e → d.block (e i) ≠ d.block j) :
    d.diag G →ₗ⁅ℂ⁆ Matrix ι ι ℂ where
  toFun x := (G.coords.lie x.val).submatrix e e
  map_add' x y := congrArg (fun M : UnitaryMatrixLie p q ↦ M.submatrix e e) (map_add G.coords.lie x.val y.val)
  map_smul' c x := congrArg (fun M : UnitaryMatrixLie p q ↦ M.submatrix e e) (map_smul G.coords.lie c x.val)
  map_lie' {x y} := by
    have hm (u v : d.diag G) := GroupMatrix.submatrix_mul e hi
      (X := G.coords.lie u.val) (G.coords.lie v.val) (fun i j h ↦ u.property _ _ (ho i j h))
    exact (congrArg (fun M : UnitaryMatrixLie p q ↦ M.submatrix e e)
      (G.coords.lie.map_lie x.val y.val)).trans (congrArg₂ (· - ·) (hm x y) (hm y x))

abbrev blockLie (G : UnitaryPair p q) : d.diag G →ₗ⁅ℂ⁆ Matrix (d.fiber k) (d.fiber k) ℂ :=
  d.factorLie G Subtype.val Subtype.val_injective (d.outside k)

theorem cut_mul {x : UnitaryMatrixLie p q} (y : UnitaryMatrixLie p q)
    (hx : d.supported Eq x) :
    d.cut k (x*y) = d.cut k x * d.cut k y :=
  GroupMatrix.submatrix_mul Subtype.val Subtype.val_injective y
    (fun i j h ↦ hx _ _ (d.outside k i j h))

end Layout

namespace Realized
variable {d : Layout J p q} {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (L : Realized d G B)
attribute [local instance] AlgHom.convGroup
variable (k : Fin J.length)
local notation "𝓘" => d.fiber k
local notation "𝓥" => 𝓘 → ℂ
local notation "𝓜" => Matrix 𝓘 𝓘 ℂ

def blockMatrix : Matrix 𝓘 𝓘 B := d.cut k (G.coords.compactCoordinateMatrix.map L.restrict)

theorem factor_group {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : ι → Fin (p+q)) (hi : Function.Injective e)
    (ho : ∀ i j, j ∉ Set.range e → d.block (e i) ≠ d.block j) :
    GroupMatrix ((G.coords.compactCoordinateMatrix.map L.restrict).submatrix e e) :=
  ((GroupMatrix.unitary G).map L.restrict).restrict e hi (fun i j h ↦ L.off _ _ (ho i j h))

theorem block_group : GroupMatrix (L.blockMatrix k) :=
  L.factor_group Subtype.val Subtype.val_injective (d.outside k)

abbrev blockRep : TauCeti.Comodule ℂ B (𝓘 → ℂ) :=
  (L.block_group k).comodule

open private toMatrix_coactComponent from ClassicalFPP.DeterminantDifferential in
theorem block_map (f : B →ₗ[ℂ] ℂ) :
    (letI := L.blockRep k
     LinearMap.toMatrixAlgEquiv' (coactComponent f)) = (L.blockMatrix k).map f := by
  let := L.blockRep k
  change LinearMap.toMatrix' (coactComponent f) = _
  rw [← LinearMap.toMatrix_eq_toMatrix',toMatrix_coactComponent,(L.block_group k).coefficients]

theorem block_point (b : B →ₐ[ℂ] ℂ) :
    LinearMap.toMatrixAlgEquiv' (atPoint b (L.blockRep k)) = d.cut k (L.matrix (toConv b)) :=
  L.block_map k b.toLinearMap

theorem block_tangent (D : AlgebraicGroupLieAlgebra ℂ B) :
    (letI := L.blockRep k
     LinearMap.toMatrixAlgEquiv' (coactComponent (tangentFunctional B D))) =
      d.blockLie k G (L.levi.inclusion D) := by
  rw [L.block_map k]
  ext i j
  exact (L.ambient_entries D i.val j.val).symm

/-! ## The defining representation of a block as a module over the Levi pair -/

theorem block_commute (b : WithConv (B →ₐ[ℂ] ℂ)) (x : d.diag G) :
    d.blockLie k G (atPoint b.ofConv L.levi.adjoint x) * d.cut k (L.matrix b) =
      d.cut k (L.matrix b) * d.blockLie k G x := by
  change d.cut k (G.coords.lie (atPoint b.ofConv L.levi.adjoint x).val) * _ =
    _ * d.cut k (G.coords.lie x.val)
  rw [← d.cut_mul k _ (show d.supported Eq (G.coords.lie
       (atPoint b.ofConv L.levi.adjoint x).val) from (atPoint b.ofConv L.levi.adjoint x).property),
      ← d.cut_mul k _ (L.matrix_diag b),L.levi_point,L.conjugate,mul_assoc,
      L.matrix_inv_mul,mul_one]

theorem action_point (b : B →ₐ[ℂ] ℂ) (v : 𝓥) :
    atPoint b (L.blockRep k) v = Matrix.toLinAlgEquiv' (d.cut k (L.matrix (toConv b))) v := by
  rw [← L.block_point k b,Matrix.toLinAlgEquiv'_toMatrixAlgEquiv']

/-- Restriction of the defining representation to one diagonal block. -/
def blockModule : Representations.{0} L.levi :=
  Representations.ofCoefficients (ModuleCat.of ℂ (𝓘 → ℂ))
    ((Matrix.toLinAlgEquiv' : 𝓜 ≃ₐ[ℂ] Module.End ℂ (𝓘 → ℂ)).toLieEquiv.toLieHom.comp
      (d.blockLie k G)) (L.blockRep k) (by
    let R := L.leviPresentation
    apply (Langlands.RealCoveringGroups.isGKModule_iff_of_coaction R.pair
      (R.action (L.blockRep k)) _ (ABPTV.asComodule (R.coaction (L.blockRep k))) (fun _ ↦ rfl)).mpr
    constructor
    · intro b x v
      rw [R.action_apply, R.action_apply, ← R.adjoint]
      rw [L.action_point, L.action_point]
      have he := congrArg Matrix.toLinAlgEquiv' (L.block_commute k (toConv (R.point b)) x)
      rw [map_mul, map_mul] at he
      exact (LinearMap.congr_fun he v).symm
    · intro D
      rw [R.contraction, ← R.embedding]
      apply (LinearMap.toMatrixAlgEquiv' : Module.End ℂ (𝓘 → ℂ) ≃ₐ[ℂ] 𝓜).injective
      rw [L.block_tangent k]
      exact (LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _).symm)

@[simp] theorem blockModule_coaction : (L.blockModule k).coaction = L.blockRep k := by
  simp only [blockModule, Representations.coaction_ofCoefficients]
  rfl

instance blockModule_finite : FiniteDimensional ℂ (L.blockModule k).V :=
  inferInstanceAs (FiniteDimensional ℂ (𝓘 → ℂ))

theorem blockModule_action (x : d.diag G) :
    LinearMap.toMatrixAlgEquiv' ((L.blockModule k).action x) = d.cut k (G.coords.lie x.val) :=
  LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' _

end Realized

end Upq.Aq

end
