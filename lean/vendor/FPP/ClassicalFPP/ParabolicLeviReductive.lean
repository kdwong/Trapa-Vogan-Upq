import ClassicalFPP.ParabolicConjugation
import ClassicalFPP.ParabolicDeformationDirection
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientRootNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanIdealDecomposition

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

private theorem sl2Triple_not_mem_solvableIdeal
    {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (I : LieIdeal ℂ L) [IsSolvable I] {h e f : L} (t : IsSl2Triple h e f) : e ∉ I := by
  intro he
  have hh : h ∈ I := by
    have hfe : ⁅f, e⁆ ∈ I := I.lie_mem he
    rw [← lie_skew, t.lie_e_f] at hfe
    exact neg_mem_iff.mp hfe
  have twice_mem {J : LieIdeal ℂ L} {x : L} (hx : (2 : ℂ) • x ∈ J) : x ∈ J := by
    have hk := J.smul_mem ((2 : ℂ)⁻¹) hx
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul] at hk
  have hf : f ∈ I := by
    apply twice_mem
    have hfh : ⁅f, h⁆ ∈ I := I.lie_mem hh
    rwa [← lie_skew, t.lie_lie_smul_f ℂ, neg_neg] at hfh
  have hseries (n : ℕ) :
      h ∈ derivedSeriesOfIdeal ℂ L n I ∧
      e ∈ derivedSeriesOfIdeal ℂ L n I ∧
      f ∈ derivedSeriesOfIdeal ℂ L n I := by
    induction n with
    | zero => exact ⟨hh, he, hf⟩
    | succ n ih =>
      obtain ⟨hh', he', hf'⟩ := ih
      rw [derivedSeriesOfIdeal_succ]
      refine ⟨t.lie_e_f ▸ LieSubmodule.lie_mem_lie he' hf', twice_mem ?_, twice_mem ?_⟩
      · exact t.lie_h_e_smul ℂ ▸ LieSubmodule.lie_mem_lie hh' he'
      · have hbr := LieSubmodule.lie_mem_lie hh' hf'
        rw [t.lie_lie_smul_f ℂ] at hbr
        exact neg_mem_iff.mp hbr
  obtain ⟨n, hn⟩ := IsSolvable.solvable ℂ I
  have hh' := (hseries n).1
  rw [(I.derivedSeries_eq_bot_iff n).mp hn] at hh'
  exact t.h_ne_zero (by simpa only [LieSubmodule.mem_bot] using hh')

universe a g

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀

/-- The common Levi is the centralizer of the parabolic grading element. -/
theorem mem_levi_iff_grading_lie_eq_zero {x : 𝔤} :
    x ∈ Q.l ↔ ⁅(Q.grading : 𝔤), x⁆ = 0 := by
  refine ⟨fun hx ↦ Q.grading_centralizes_levi ⟨x, hx⟩, fun hx ↦ ?_⟩
  have he : x ∈ Q.gradingAction.eigenspace 0 := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(Q.grading : 𝔤), x⁆ = (0 : ℂ) • x
    rwa [zero_smul]
  change x ∈ Q.l.toSubmodule
  rw [Q.levi_eq_gradingPart]
  exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simp : (0 : ℂ).re = 0) he)

private theorem rootVector_not_mem_solvableIdeal
    (I : LieIdeal ℂ Q.l) [IsSolvable I] (x : Q.l) (χ : Weight ℂ Q.C.h 𝔤)
    (hχ : χ.IsNonZero) (hx : (x : 𝔤) ∈ rootSpace Q.C.h χ) (hx0 : (x : 𝔤) ≠ 0) : x ∉ I := by
  intro hxI
  have hz : χ Q.grading = 0 :=
    (smul_eq_zero.mp ((IsKilling.lie_eq_smul_of_mem_rootSpace hx Q.grading).symm.trans
      (Q.grading_centralizes_levi x))).resolve_right hx0
  obtain ⟨h, e, f, ht, he, hf⟩ := IsKilling.exists_isSl2Triple_of_weight_isNonZero hχ
  have hel : e ∈ Q.l := Q.mem_levi_iff_grading_lie_eq_zero.mpr (by
    have hb := IsKilling.lie_eq_smul_of_mem_rootSpace he Q.grading
    change ⁅(Q.grading : 𝔤), e⁆ = χ Q.grading • e at hb
    rw [hb, hz, zero_smul])
  have hfl : f ∈ Q.l := Q.mem_levi_iff_grading_lie_eq_zero.mpr (by
    have hb := IsKilling.lie_eq_smul_of_mem_rootSpace hf Q.grading
    change ⁅(Q.grading : 𝔤), f⁆ = -(χ Q.grading) • f at hb
    rw [hb, hz, neg_zero, zero_smul])
  let eL : Q.l := ⟨e, hel⟩
  let fL : Q.l := ⟨f, hfl⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (IsKilling.finrank_rootSpace_eq_one χ hχ)
    (x := ⟨(x : 𝔤), hx⟩) (fun heq ↦ hx0 (congrArg Subtype.val heq)) ⟨e, he⟩
  have hce : c • x = eL := Subtype.ext (congrArg (fun z : rootSpace Q.C.h χ ↦ (z : 𝔤)) hc)
  have htL : IsSl2Triple ⁅eL, fL⁆ eL fL := by
    refine ⟨fun hzero ↦ ht.h_ne_zero (ht.lie_e_f.symm.trans (congrArg Subtype.val hzero)),
      rfl, Subtype.ext ?_, Subtype.ext ?_⟩
    · change ⁅⁅e, f⁆, e⁆ = 2 • e
      rw [ht.lie_e_f, ht.lie_h_e_nsmul]
    · change ⁅⁅e, f⁆, f⁆ = -(2 • f)
      rw [ht.lie_e_f, ht.lie_h_f_nsmul]
  exact sl2Triple_not_mem_solvableIdeal I htL (hce ▸ I.smul_mem c hxI)

private theorem solvableIdeal_image_le_cartan (I : LieIdeal ℂ Q.l) [IsSolvable I] :
    I.toSubmodule.map Q.l.incl.toLinearMap ≤ Q.C.h.toSubmodule := by
  let W : LieSubmodule ℂ Q.C.h 𝔤 :=
    { toSubmodule := I.toSubmodule.map Q.l.incl.toLinearMap
      lie_mem := by
        intro y x hx
        obtain ⟨xL, hxL, rfl⟩ := hx
        let yL : Q.l := ⟨(y : 𝔤), Q.cartan_le_levi y.property⟩
        exact ⟨⁅yL, xL⁆, I.lie_mem hxL, rfl⟩ }
  change W.toSubmodule ≤ Q.C.h.toSubmodule
  rw [congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := W)),
    LieSubmodule.iSup_toSubmodule]
  refine iSup_le fun χ x hx ↦ ?_
  change x ∈ W ∧ x ∈ rootSpace Q.C.h χ at hx
  by_cases hχ : χ.IsZero
  · have hxC := hx.2
    rwa [(Weight.coe_eq_zero_iff χ).mpr hχ, rootSpace_zero_eq] at hxC
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨xL, hIx, rfl⟩ := hx.1
  exact (Q.rootVector_not_mem_solvableIdeal I xL χ (by exact hχ) hx.2 hx0 hIx).elim

/-- The solvable radical of the actual Levi Lie algebra is central. -/
theorem levi_hasCentralRadical : HasCentralRadical ℂ Q.l := by
  let I := radical ℂ Q.l
  have hI := Q.solvableIdeal_image_le_cartan I
  refine hasCentralRadical_of_radical_le ℂ Q.l (fun x hx ↦
    (mem_maxTrivSubmodule ℂ Q.l Q.l x).mpr fun y ↦ ?_)
  let xC : Q.C.h := ⟨(x : 𝔤), hI ⟨x, hx, rfl⟩⟩
  let w : Q.C.h := ⟨(⁅y, x⁆ : Q.l), hI ⟨⁅y, x⁆, I.lie_mem hx, rfl⟩⟩
  have hw : w = 0 := (IsKilling.traceForm_cartan_nondegenerate ℂ 𝔤 Q.C.h).1 w (fun z ↦ by
    change killingForm ℂ 𝔤 ⁅(y : 𝔤), (x : 𝔤)⁆ (z : 𝔤) = 0
    have hbr : ⁅(x : 𝔤), (z : 𝔤)⁆ = 0 :=
      congrArg Subtype.val (LieModule.IsTrivial.trivial xC z)
    rw [traceForm_apply_lie_apply, hbr, map_zero])
  exact Subtype.ext (congrArg (fun z : Q.C.h ↦ (z : 𝔤)) hw)

/-- The Cartan in the Levi is the given ambient Cartan with codomain restricted to the Levi. -/
abbrev leviCartan : LieSubalgebra ℂ Q.l := Q.C.h.comap Q.l.incl

def leviCartanEquiv : Q.C.h ≃ₗ⁅ℂ⁆ Q.leviCartan where
  toFun x := ⟨⟨x, Q.cartan_le_levi x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

theorem leviCartan_isCartan : Q.leviCartan.IsCartanSubalgebra := by
  let j := Q.leviCartanEquiv.symm.toLieHom
  have hj : Function.Injective j := Q.leviCartanEquiv.symm.injective
  refine ⟨hj.lieAlgebra_isNilpotent, le_antisymm ?_ Q.leviCartan.le_normalizer⟩
  intro x hx
  change (x : 𝔤) ∈ Q.C.h
  have hn : (x : 𝔤) ∈ Q.C.h.normalizer := by
    refine (Q.C.h.mem_normalizer_iff (x : 𝔤)).mpr fun y hy ↦ ?_
    let yL : Q.l := ⟨y, Q.cartan_le_levi hy⟩
    exact (Q.leviCartan.mem_normalizer_iff x).mp hx yL hy
  rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn

abbrev leviCenter := center ℂ Q.l

abbrev leviDerived := derivedSeries ℂ Q.l 1

/-- Addition identifies the Levi with the product of its actual center and derived ideal. -/
def leviCenterDerivedEquiv : (Q.leviCenter × Q.leviDerived) ≃ₗ⁅ℂ⁆ Q.l :=
  letI := Q.levi_hasCentralRadical
  (exists_lieEquiv_prod_of_isCompl_ideals Q.leviCenter Q.leviDerived
    (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_center_derivedSeries _ _))).choose

theorem leviCenterDerivedEquiv_apply (z : Q.leviCenter) (x : Q.leviDerived) :
    Q.leviCenterDerivedEquiv (z, x) = (z : Q.l) + (x : Q.l) := by
  let : HasCentralRadical ℂ Q.l := Q.levi_hasCentralRadical
  exact (exists_lieEquiv_prod_of_isCompl_ideals Q.leviCenter Q.leviDerived
    (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_center_derivedSeries _ _))).choose_spec.2 z x

abbrev leviDerivedCartan : LieSubalgebra ℂ Q.leviDerived :=
  Q.leviCartan.comap Q.leviDerived.incl

theorem leviDerivedCartan_isCartan : Q.leviDerivedCartan.IsCartanSubalgebra :=
  letI := Q.levi_hasCentralRadical
  letI := Q.leviCartan_isCartan
  isCartanSubalgebra_comap_derivedSeries Q.leviCartan

theorem leviDerived_isKilling : IsKilling ℂ Q.leviDerived :=
  letI := Q.levi_hasCentralRadical
  isKilling_derivedSeries

end ClassicalFPP.ProperThetaStableParabolic
