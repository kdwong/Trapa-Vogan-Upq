import Upq.CompactGenerators

/-! # Evaluation of compact intertwiners on a highest vector -/

noncomputable section
open ClassicalFPP ClassicalFPP.RationalComodule
open scoped TensorProduct
namespace Upq
open Upq.Compact
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p n : ℕ} {G : UnitaryPair p n} {T : Representations.{0} G.pair}


namespace UnitaryPair
variable (G : UnitaryPair p n)
local notation "𝒜" => ℂ ⊗[ℝ] G.A₀
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (𝒜)
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

variable (c : RationalRepresentation G.A₀ V)
abbrev Homs (μ : Dominant p n) :=
  let _ := (G.rep μ).action
  let _ := c
  TauCeti.Comodule.Hom ℂ (𝒜) (Fin (G.rep μ).dim → ℂ) V

lemma evaluation (μ : Dominant p n) {v : Fin (G.rep μ).dim → ℂ}
    (hv : v ∈ Compact.highest (G.diff (G.rep μ).action) μ) (hn : v ≠ 0) :
    let _ := (G.rep μ).action
    let _ := c
    ∃ f : G.Homs c μ ≃ₗ[ℂ] Compact.highest (G.diff c) μ, ∀ F, (f F).val = F.toLinearMap v := by
  intro _ _
  have int (F : G.Homs c μ) :
      Intertwines (G.diff (G.rep μ).action) (G.diff c) F.toLinearMap :=
    fun ij x ↦ (differential_natural (G.root ij.val.1 ij.val.2) F x).symm
  let f : G.Homs c μ →ₗ[ℂ] Compact.highest (G.diff c) μ :=
    { toFun := fun F ↦ ⟨F.toLinearMap v,(int F).map_highest hv⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨LinearEquiv.ofBijective f ⟨?_,?_⟩,fun _ ↦ rfl⟩
  · intro F H e
    let K := LinearMap.ker (F.toLinearMap - H.toLinearMap)
    have hz : v ∈ K := LinearMap.mem_ker.mpr (sub_eq_zero.mpr (congrArg Subtype.val e))
    have hs : Stable (G.diff (G.rep μ).action) K := by
      intro i j e x hx
      have hxy : F.toLinearMap x = H.toLinearMap x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
      apply LinearMap.mem_ker.mpr
      exact sub_eq_zero.mpr (((int F) ⟨(i,j),e⟩ x).trans
        ((congrArg (G.diff c i j) hxy).trans ((int H) ⟨(i,j),e⟩ x).symm))
    have hzero := LinearMap.ker_eq_top.mp (G.simple_diff (G.rep μ) hs
      ((Submodule.ne_bot_iff _).mpr ⟨v,hz,hn⟩))
    exact TauCeti.Comodule.Hom.ext fun x ↦ LinearMap.congr_fun (sub_eq_zero.mp hzero) x
  · intro y
    obtain ⟨A,hA,he⟩ := interpolate (G.rational_diff _) (G.rational_diff c) hv hn y.property
    exact ⟨⟨A,G.colinear _ _ hA⟩,Subtype.ext he⟩

lemma compare (μ : Dominant p n) :
    (G.rep μ).isotypic c = isotype (G.diff c) μ ∧
    Module.finrank ℂ (G.Homs c μ) = Module.finrank ℂ (Compact.highest (G.diff c) μ) := by
  let _ := c
  let _ := (G.rep μ).action
  obtain ⟨v,hv,hn⟩ := G.rep_top μ
  obtain ⟨f,hf⟩ := G.evaluation c μ hv hn
  refine ⟨le_antisymm ?_ ?_,f.finrank_eq⟩
  · unfold CompactType.isotypic
    refine iSup_le fun F ↦ ?_
    have hF : Intertwines (G.diff (G.rep μ).action) (G.diff c) F.toLinearMap :=
      fun ij x ↦ (differential_natural (G.root ij.val.1 ij.val.2) F x).symm
    have eq := G.simple_diff (G.rep μ) (isotype_stable _ μ)
      ((Submodule.ne_bot_iff _).mpr ⟨v,highest_le _ _ hv,hn⟩)
    rintro _ ⟨x,rfl⟩
    exact hF.map_isotype (by rw [eq]; trivial)
  · refine sInf_le ⟨?_,?_⟩
    · let N := (G.rep μ).isotypicComodule c
      have he : (G.rep μ).isotypic c = N.toSubmodule :=
        ((G.rep μ).isotypicComodule_toSubmodule c).symm
      rw [he]
      exact fun i j _ _ hx ↦ N.rid_lTensor_coact_mem (tangentFunctional (𝒜) (G.root i j)) hx
    · intro y hy
      obtain ⟨F,hF⟩ := f.surjective ⟨y,hy⟩
      unfold CompactType.isotypic
      exact (le_iSup (fun g : G.Homs c μ ↦ LinearMap.range g.toLinearMap) F)
        ⟨v,(hf F).symm.trans (congrArg Subtype.val hF)⟩

lemma agreement (T : Representations.{0} G.pair) (i j : Index p n) (e : sign i = sign j) :
    G.units T i j = G.diff T.coaction i j :=
  (G.units_tangent T (G.matrix e)).trans (T.differential _)
end UnitaryPair

end Upq
