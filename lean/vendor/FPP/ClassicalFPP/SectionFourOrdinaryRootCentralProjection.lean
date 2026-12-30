import ClassicalFPP.SectionFourReductiveCentralProjection

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

/-- The PBW central congruence holds whenever the chosen generalized
root spaces are ordinary weight spaces. This formulation retains the
centre and imposes no Killing-form hypothesis on the Lie algebra. -/
theorem central_mem_levi_sup_positive_of_ordinary_rootSpaces
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (h : LieSubalgebra ℂ g) [LieRing.IsNilpotent h]
    (hroot : ∀ a : h → ℂ, rootSpace h a = weightSpace g a)
    (H : h) (l : LieSubalgebra ℂ g)
    (hlevi : ∀ a : Module.Dual ℂ h, (a H).re = 0 →
      (rootSpace h (a : h → ℂ)).toSubmodule ≤ l.toSubmodule)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) :
    let i := TauCeti.UniversalEnvelopingAlgebra.map ℂ l.incl
    let J := Submodule.span ℂ {u : UniversalEnvelopingAlgebra ℂ g |
      ∃ (X : positiveRootSubalgebra h H) (v : UniversalEnvelopingAlgebra ℂ g),
        u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v}
    z.val ∈ i.toLinearMap.range ⊔ J := by
  classical
  let p := positiveRootSubalgebra h H
  let C := nonnegativeRootSubalgebra h (-H)
  let sp : Set p := {x | ∃ a : Module.Dual ℂ h,
    0 < (a H).re ∧ (x : g) ∈ rootSpace h (a : h → ℂ)}
  let sc : Set C := {x | ∃ a : Module.Dual ℂ h,
    (a H).re ≤ 0 ∧ (x : g) ∈ rootSpace h (a : h → ℂ)}
  have hsp : ⊤ ≤ Submodule.span ℂ sp :=
    ParabolicPBW.root_vectors_span_subalgebra h p {a | 0 < (a H).re} (by
      simp only [p, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, Set.mem_ofPred_eq])
  have hsc : ⊤ ≤ Submodule.span ℂ sc :=
    ParabolicPBW.root_vectors_span_subalgebra h C {a | (a H).re ≤ 0} (by
      simp only [C, nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule,
        Set.mem_ofPred_eq, map_neg, Complex.neg_re, neg_nonneg])
  let I := ↥((linearIndepOn_empty ℂ (id : p → p)).extend (Set.empty_subset sp))
  let J := ↥((linearIndepOn_empty ℂ (id : C → C)).extend (Set.empty_subset sc))
  let bp : Module.Basis I ℂ p := Module.Basis.ofSpan hsp
  let bc : Module.Basis J ℂ C := Module.Basis.ofSpan hsc
  have hbp (i : I) : ∃ a : Module.Dual ℂ h,
      0 < (a H).re ∧ (bp i : g) ∈ rootSpace h (a : h → ℂ) :=
    Module.Basis.ofSpan_subset hsp (Set.mem_range_self i)
  have hbc (j : J) : ∃ a : Module.Dual ℂ h,
      (a H).re ≤ 0 ∧ (bc j : g) ∈ rootSpace h (a : h → ℂ) :=
    Module.Basis.ofSpan_subset hsc (Set.mem_range_self j)
  choose ap hap hbp using hbp
  choose ac hac hbc using hbc
  letI : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  letI : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  have he {a : h → ℂ} {x : g} (hx : x ∈ rootSpace h a) (T : h) :
      ⁅(T : g), x⁆ = a T • x := by
    rw [hroot a] at hx
    exact (mem_weightSpace a x).mp hx T
  exact ParabolicPBW.central_mem_levi_sup_positive_of_weighted_bases p C l
    (isCompl_positive_nonpositive_rootSubalgebra h H) bp bc (H : g)
    (fun i ↦ ap i H) (fun j ↦ ac j H)
    (fun i ↦ he (hbp i) H) (fun j ↦ he (hbc j) H) hac
    (fun j hj ↦ hlevi (ac j) hj (hbc j)) z

end ClassicalFPP.SectionFour
