import ClassicalFPP.BlockUnitriangularHopf
import ClassicalFPP.RationalTangentJordan
import ClassicalFPP.LocallyFiniteJordanParts
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

noncomputable section

open LieAlgebra Module Matrix TauCeti.Comodule
open ClassicalFPP.SectionFour
open scoped TensorProduct

namespace ClassicalFPP.RationalComodule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {B C V : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [CommRing C] [HopfAlgebra ℂ C] [AddCommGroup V] [Module ℂ V]
  [TauCeti.Comodule ℂ B V] {n : ℕ}

local notation "𝔩" A:arg => AlgebraicGroupLieAlgebra ℂ A

/-- The tangent of a subgroup defined by coefficient equations consists
of the tangents annihilating each equation. -/
theorem mem_tangentRange_iff_annihilates_generators
    (r : B →ₐc[ℂ] C) (hr : Function.Surjective r)
    {ι : Type*} (f : ι → B)
    (hf : RingHom.ker r.toAlgHom.toRingHom = Ideal.span (Set.range f))
    (D : 𝔩 B) :
    D ∈ (coordinateTangentMap r).range ↔ ∀ i, tangentFunctional B D (f i) = 0 := by
  constructor
  · rintro ⟨E, rfl⟩ i
    have h : r (f i) = 0 := show f i ∈ RingHom.ker r.toAlgHom.toRingHom from
      hf.symm ▸ Ideal.subset_span ⟨i, rfl⟩
    change tangentFunctional B (coordinateTangentMap r E) (f i) = 0
    rw [coordinateTangentMap_functional, LinearMap.comp_apply]
    exact (congrArg (tangentFunctional C E) h).trans (map_zero _)
  · intro h
    have hk : LinearMap.ker r.toCoalgHom.toLinearMap ≤ LinearMap.ker (tangentFunctional B D) := by
      intro a ha
      have ha' : a ∈ Ideal.span (Set.range f) :=
        hf ▸ (show a ∈ RingHom.ker r.toAlgHom.toRingHom from ha)
      clear ha
      change tangentFunctional B D a = 0
      induction ha' using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul x y hy hDy =>
        have hy' : r y = 0 := show y ∈ RingHom.ker r.toAlgHom.toRingHom from hf.symm ▸ hy
        have hε : Coalgebra.counit (R := ℂ) y = 0 := by
          rw [← CoalgHomClass.counit_comp_apply r, hy', map_zero]
        change tangentFunctional B D (x * y) = 0
        rw [tangentFunctional_mul, hε, hDy, mul_zero, mul_zero, add_zero]
    obtain ⟨E, hE⟩ := exists_tangentFunctional_descend r hr D hk
    exact ⟨E, tangentFunctional_injective ((coordinateTangentMap_functional r E).trans hE)⟩

/-- The matrix of the differentiated representation has entries given
by the tangent functional applied to the matrix coefficients. -/
theorem toMatrix_lieAction (b : Basis (Fin n) ℂ V) (D : 𝔩 B) (i j : Fin n) :
    LinearMap.toMatrix b b (lieAction V D) i j =
      tangentFunctional B D (coefficientMatrix (C := B) b i j) := by
  rw [LinearMap.toMatrix_apply, coefficientMatrix_apply, evaluate_matrixCoefficient_tangent]
  rfl

/-- A faithful coordinate morphism gives a faithful differential. -/
theorem lieAction_injective_of_surjective_coordinate
    (b : Basis (Fin n) ℂ V) (hb : Function.Surjective (coordinateBialgHom (H := B) b)) :
    Function.Injective (lieAction (B := B) V) := by
  intro D E h
  let f := (coordinateBialgHom (H := B) b).toAlgHom
  have he : (tangentDualNumberPoint D).comp f = (tangentDualNumberPoint E).comp f := by
    apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext ℂ n
    intro i j
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    erw [coordinateBialgHom_X]
    apply TrivSqZeroExt.ext
    · rfl
    · change tangentFunctional B D (coefficientMatrix (C := B) b i j) =
        tangentFunctional B E (coefficientMatrix (C := B) b i j)
      rw [← toMatrix_lieAction b D i j, ← toMatrix_lieAction b E i j, h]
  apply algebraicTangent_ext
  intro x
  obtain ⟨a, rfl⟩ := hb x
  exact congrArg TrivSqZeroExt.snd (AlgHom.congr_fun he a)

private theorem toMatrix_lieAction_diagonal
    (b : Basis (Fin n) ℂ V) (D : 𝔩 B) (w : Fin n → ℂ)
    (hw : ∀ j, lieAction V D (b j) = w j • b j) :
    LinearMap.toMatrix b b (lieAction V D) = diagonal w := by
  ext i j
  rw [LinearMap.toMatrix_apply, hw j, map_smul, b.repr_self]
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

private theorem iSup_eigenspace_ad_of_rational_eigenbasis
    (b : Basis (Fin n) ℂ V) (hb : Function.Surjective (coordinateBialgHom (H := B) b))
    (D : 𝔩 B) (w : Fin n → ℂ) (hw : ∀ j, lieAction V D (b j) = w j • b j) :
    (⨆ a : ℂ, (ad ℂ (𝔩 B) D).eigenspace a) = ⊤ := by
  let f := (LinearMap.toMatrixAlgEquiv b).toAlgHom.toLieHom.comp (lieAction (B := B) V)
  have hi : Function.Injective f :=
    (LinearMap.toMatrixAlgEquiv b).injective.comp (lieAction_injective_of_surjective_coordinate b hb)
  have hD : f D = diagonal w := toMatrix_lieAction_diagonal b D w hw
  let T := ad ℂ (𝔩 B) D
  let S := ad ℂ (Matrix (Fin n) (Fin n) ℂ) (diagonal w)
  have hfun (d : 𝔩 B) : f (T d) = S (f d) := by
    change f ⁅D, d⁆ = ⁅diagonal w, f d⁆
    rw [f.map_lie, hD]
  have hfs : FiniteDimensional ℂ (𝔩 B) := Module.Finite.of_injective f.toLinearMap hi
  letI := hfs
  apply top_unique
  rw [← T.iSup_maxGenEigenspace_eq_top]
  apply iSup_le
  intro a d hd
  apply le_iSup (fun a : ℂ ↦ T.eigenspace a) a
  have hd' : f d ∈ S.maxGenEigenspace a :=
    map_maxGenEigenspace_of_intertwining f.toLinearMap hfun a hd
  let R := S - a • (1 : End ℂ (Matrix (Fin n) (Fin n) ℂ))
  have hR (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
      R X i j = (w i - w j - a) * X i j := by
    change ((diagonal w * X - X * diagonal w) - a • X) i j = _
    rw [Matrix.sub_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hp (k : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
      (R ^ k) X i j = (w i - w j - a) ^ k * X i j := by
    induction k generalizing X with
    | zero => simp
    | succ k ih => rw [pow_succ, End.mul_apply, ih, hR, pow_succ, mul_assoc]
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).mp hd'
  have hzero : R (f d) = 0 := by
    ext i j
    rw [hR, Matrix.zero_apply]
    have he := congrFun (congrFun hk i) j
    rw [show ((S - a • 1) ^ k) (f d) i j = (R ^ k) (f d) i j from rfl, hp,
      Matrix.zero_apply] at he
    rcases mul_eq_zero.mp he with h | h
    · rw [eq_zero_of_pow_eq_zero h, zero_mul]
    · rw [h, mul_zero]
  apply End.mem_eigenspace_iff.mpr
  apply hi
  rw [hfun, map_smul]
  exact sub_eq_zero.mp hzero

/-- The strictly lower block subgroup and the upper block subgroup
have complementary tangent subalgebras in a faithful eigenbasis. -/
theorem blockSubgroups_tangent_isCompl
    (b : Basis (Fin n) ℂ V) (hb : Function.Surjective (coordinateBialgHom (H := B) b))
    (D : 𝔩 B) (w : Fin n → ℂ) (hw : ∀ j, lieAction V D (b j) = w j • b j) (z : ℂ) :
    let l := fun i ↦ (z * w i).re
    let J := blockUnitriangularHopfIdeal (B := B) b (OrderDual.toDual ∘ l)
    let K := blockTriangularHopfIdeal (B := B) b l
    let r := Bialgebra.Quotient.mkBialgHom (R := ℂ) J.toIdeal
    let s := Bialgebra.Quotient.mkBialgHom (R := ℂ) K.toIdeal
    IsCompl (coordinateTangentMap r).range.toSubmodule
      (coordinateTangentMap s).range.toSubmodule := by
  dsimp only
  classical
  let l (i : Fin n) := (z * w i).re
  let J := blockUnitriangularHopfIdeal (B := B) b (OrderDual.toDual ∘ l)
  let K := blockTriangularHopfIdeal (B := B) b l
  let r := Bialgebra.Quotient.mkBialgHom (R := ℂ) J.toIdeal
  let s := Bialgebra.Quotient.mkBialgHom (R := ℂ) K.toIdeal
  let f (d : 𝔩 B) := LinearMap.toMatrix b b (lieAction V d)
  have hI (d : 𝔩 B) (i j : Fin n) :
      tangentFunctional B d ((1 : Matrix (Fin n) (Fin n) B) i j) = 0 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij, tangentFunctional]
  have hr (d : 𝔩 B) :
      d ∈ (coordinateTangentMap r).range ↔ ∀ i j, l i ≤ l j → f d i j = 0 := by
    rw [mem_tangentRange_iff_annihilates_generators r (Ideal.Quotient.mk_surjective)
      _ ((Ideal.mk_ker (I := J.toIdeal)).trans
        (blockUnitriangularHopfIdeal_toIdeal (B := B) b (OrderDual.toDual ∘ l)))]
    constructor
    · intro h i j hij
      have e := h ⟨(i, j), hij⟩
      change tangentFunctional B d (coefficientMatrix (C := B) b i j -
        (1 : Matrix (Fin n) (Fin n) B) i j) = 0 at e
      rw [map_sub, hI, sub_zero] at e
      exact (toMatrix_lieAction b d i j).trans e
    · rintro h ⟨⟨i, j⟩, hij⟩
      change tangentFunctional B d (coefficientMatrix (C := B) b i j -
        (1 : Matrix (Fin n) (Fin n) B) i j) = 0
      rw [map_sub, hI, sub_zero]
      exact (toMatrix_lieAction b d i j).symm.trans (h i j hij)
  have hs (d : 𝔩 B) :
      d ∈ (coordinateTangentMap s).range ↔ ∀ i j, l j < l i → f d i j = 0 := by
    rw [mem_tangentRange_iff_annihilates_generators s (Ideal.Quotient.mk_surjective)
      _ ((Ideal.mk_ker (I := K.toIdeal)).trans (blockTriangularHopfIdeal_toIdeal (B := B) b l))]
    constructor
    · intro h i j hij
      exact (toMatrix_lieAction b d i j).trans (h ⟨(i, j), hij⟩)
    · rintro h ⟨⟨i, j⟩, hij⟩
      exact (toMatrix_lieAction b d i j).symm.trans (h i j hij)
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · intro d hd hd'
    apply lieAction_injective_of_surjective_coordinate b hb
    apply (LinearMap.toMatrixAlgEquiv b).injective
    rw [map_zero, map_zero]
    ext i j
    change f d i j = 0
    rcases le_or_gt (l i) (l j) with h | h
    · exact (hr d).mp hd i j h
    · exact (hs d).mp hd' i j h
  · apply top_unique
    rw [← iSup_eigenspace_ad_of_rational_eigenbasis b hb D w hw]
    apply iSup_le
    intro a d hd
    have he (i j : Fin n) (hne : w i - w j ≠ a) : f d i j = 0 := by
      let g := (LinearMap.toMatrixAlgEquiv b).toAlgHom.toLieHom.comp (lieAction (B := B) V)
      have hD : g D = diagonal w := toMatrix_lieAction_diagonal b D w hw
      have h := congrArg g (End.mem_eigenspace_iff.mp hd)
      change g ⁅D, d⁆ = g (a • d) at h
      rw [g.map_lie, map_smul, hD] at h
      have h' := congrFun (congrFun h i) j
      change (diagonal w * f d - f d * diagonal w) i j = (a • f d) i j at h'
      rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at h'
      have hz : (w i - w j - a) * f d i j = 0 := by
        calc
          _ = w i * f d i j - f d i j * w j - a * f d i j := by ring
          _ = 0 := sub_eq_zero.mpr h'
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
    by_cases hpos : 0 < (z * a).re
    · apply Submodule.mem_sup_left
      apply (hr d).mpr
      intro i j hij
      apply he i j
      intro h
      rw [← h, mul_sub, Complex.sub_re] at hpos
      exact (not_lt_of_ge (sub_nonpos.mpr hij)) hpos
    · apply Submodule.mem_sup_right
      apply (hs d).mpr
      intro i j hij
      apply he i j
      intro h
      rw [← h, mul_sub, Complex.sub_re] at hpos
      exact hpos (sub_pos.mpr hij)

/-- There is a faithful matrix realization in an eigenbasis for any
tangent that acts diagonalizably in a detecting representation. -/
theorem exists_faithful_eigenbasis
    [Algebra.FiniteType ℂ B]
    (D : 𝔩 B) (hi : Function.Injective (lieAction (B := B) V))
    (hV : (⨆ a : ℂ, (lieAction V D).eigenspace a) = ⊤) :
    ∃ (N : TauCeti.Subcomodule ℂ B B) (n : ℕ) (b : Basis (Fin n) ℂ N)
      (w : Fin n → ℂ), Function.Surjective (coordinateBialgHom (H := B) b) ∧
        ∀ j, lieAction N D (b j) = w j • b j := by
  classical
  obtain ⟨N, hN, hcoeff⟩ :=
    exists_finite_subcomodule_matrixCoefficientSubalgebra_eq_top (k := ℂ) (C := B)
  letI : FiniteDimensional ℂ N := hN
  let T := lieAction N D
  have hT : (⨆ a : ℂ, T.eigenspace a) = ⊤ :=
    tangent_eigenspaces_span_of_detecting_representation hi D hV
  let h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top T.eigenspaces_iSupIndep hT
  let c (a : ℂ) := Basis.ofVectorSpace ℂ (T.eigenspace a)
  let b₀ := h.collectedBasis c
  letI := FiniteDimensional.fintypeBasisIndex b₀
  let e := Fintype.equivFin (Σ a : ℂ, ↥(Basis.ofVectorSpaceIndex ℂ (T.eigenspace a)))
  let b := b₀.reindex e
  refine ⟨N, _, b, fun i ↦ (e.symm i).1, ?_, ?_⟩
  · change Function.Surjective (coordinateBialgHom (H := B) b).toAlgHom
    rw [← AlgHom.range_eq_top]
    apply top_unique
    rw [← hcoeff]
    exact matrixCoefficientSubalgebra_le_coordinateBialgHom_range b
  · intro i
    apply End.mem_eigenspace_iff.mp
    rw [show b i = b₀ (e.symm i) from Basis.reindex_apply b₀ e i]
    exact h.collectedBasis_mem c (e.symm i)

/-- The two opposite triangular subgroups intersect trivially over
every complex algebra, including algebras with nilpotent elements. -/
theorem blockSubgroups_intersection_is_identity
    {R : Type v} [CommRing R] [Algebra ℂ R]
    {Γ : Type v} [LinearOrder Γ] (l : Fin n → Γ)
    (b : Basis (Fin n) ℂ V) (hb : Function.Surjective (coordinateBialgHom (H := B) b))
    (p : B →ₐ[ℂ] R)
    (hp : (blockTriangularHopfIdeal b l).toIdeal ≤ RingHom.ker p.toRingHom)
    (hp' : (blockUnitriangularHopfIdeal b (OrderDual.toDual ∘ l)).toIdeal ≤
      RingHom.ker p.toRingHom) :
    p = (Algebra.ofId ℂ R).comp (Bialgebra.counitAlgHom ℂ B) := by
  let f := (coordinateBialgHom (H := B) b).toAlgHom
  let ε := (Algebra.ofId ℂ R).comp (Bialgebra.counitAlgHom ℂ B)
  have hx : p.comp f = ε.comp f := by
    apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext ℂ n
    intro i j
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    erw [coordinateBialgHom_X]
    have h (i j : Fin n) : ε (coefficientMatrix (C := B) b i j) =
        (1 : Matrix (Fin n) (Fin n) R) i j := by
      change algebraMap ℂ R (Coalgebra.counit (R := ℂ) (coefficientMatrix (C := B) b i j)) = _
      by_cases hij : i = j <;> simp [counit_coefficientMatrix, Matrix.one_apply, hij]
    rw [h]
    rcases le_or_gt (l i) (l j) with h | h
    · exact (blockUnitriangularHopfIdeal_le_ker_iff b (OrderDual.toDual ∘ l) p).mp hp' i j h
    · exact ((blockTriangularHopfIdeal_le_ker_iff b l p).mp hp h).trans
        (Matrix.one_apply_ne (fun e ↦ h.ne (congrArg l e).symm)).symm
  ext a
  obtain ⟨x, rfl⟩ := hb a
  exact AlgHom.congr_fun hx x

end ClassicalFPP.RationalComodule
