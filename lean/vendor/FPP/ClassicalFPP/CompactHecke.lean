import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
import Mathlib.Algebra.DirectSum.Module
import TauCeti.Algebra.Coalgebra.Subcoalgebra.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Basic

noncomputable section

open WithConv
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.CompactHecke

variable {C ι : Type*} [AddCommGroup C] [Module ℂ C] [Coalgebra ℂ C]
  (D : ι → TauCeti.Subcoalgebra ℂ C)

local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)

/-- A functional has finite support if it vanishes on all but finitely many coalgebra summands. -/
def SupportedOn (s : Finset ι) (f : C⋆) : Prop :=
  ∀ i ∉ s, ∀ x ∈ D i, f x = 0

/-- Convolution on a subcoalgebra only uses the two restricted functionals. -/
theorem mul_congr_on (E : TauCeti.Subcoalgebra ℂ C) {f f' g g' : C⋆}
    (hf : ∀ x ∈ E, f x = f' x) (hg : ∀ x ∈ E, g x = g' x) {x : C} (hx : x ∈ E) :
    (f * g) x = (f' * g') x := by
  obtain ⟨t, ht⟩ := E.comul_mem hx
  have ef : f.ofConv.comp E.carrier.subtype = f'.ofConv.comp E.carrier.subtype :=
    LinearMap.ext fun v ↦ hf v v.property
  have eg : g.ofConv.comp E.carrier.subtype = g'.ofConv.comp E.carrier.subtype :=
    LinearMap.ext fun v ↦ hg v v.property
  simp only [LinearMap.convMul_apply, ← ht, TensorProduct.map_map, ef, eg]

theorem SupportedOn.mul_left {s : Finset ι} {g : C⋆} (hg : SupportedOn D s g) (f : C⋆) :
    SupportedOn D s (f * g) := by
  intro i hi x hx
  rw [mul_congr_on (D i) (f' := f) (g' := 0) (fun _ _ ↦ rfl) (hg i hi) hx, mul_zero]
  rfl

theorem SupportedOn.mul_right {s : Finset ι} {f : C⋆} (hf : SupportedOn D s f) (g : C⋆) :
    SupportedOn D s (f * g) := by
  intro i hi x hx
  rw [mul_congr_on (D i) (f' := 0) (g' := g) (hf i hi) (fun _ _ ↦ rfl) hx, zero_mul]
  rfl

/-- The compact Hecke algebra of a coalgebra split into its simple summands,
realized as finitely supported functionals with the convolution product. -/
def algebra : NonUnitalSubalgebra ℂ C⋆ where
  carrier := {f | ∃ s : Finset ι, SupportedOn D s f}
  zero_mem' := ⟨∅, fun _ _ _ _ ↦ rfl⟩
  add_mem' := by
    classical
    rintro f g ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun i hi x hx ↦ ?_⟩
    change f x + g x = 0
    rw [hs i (fun h ↦ hi (Finset.mem_union_left _ h)) x hx,
      ht i (fun h ↦ hi (Finset.mem_union_right _ h)) x hx, add_zero]
  smul_mem' := by
    rintro a f ⟨s, hs⟩
    refine ⟨s, fun i hi x hx ↦ ?_⟩
    change a • f x = 0
    rw [hs i hi x hx, smul_zero]
  mul_mem' := by
    rintro f g ⟨s, hs⟩ _
    exact ⟨s, hs.mul_right D g⟩

section LocalUnits

variable [DecidableEq ι] (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))

private abbrev decomposition :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i ↦ (D i).toSubmodule)) hD

private def supportedCounit (s : Finset ι) : C →ₗ[ℂ] ℂ :=
  (DirectSum.toModule ℂ ι ℂ fun i ↦
    if i ∈ s then Coalgebra.counit.comp (D i).toSubmodule.subtype else 0).comp
    (decomposition D hD).symm.toLinearMap

private theorem supportedCounit_apply (s : Finset ι) (i : ι) (x : C) (hx : x ∈ D i) :
    supportedCounit D hD s x = if i ∈ s then Coalgebra.counit (R := ℂ) x else 0 := by
  let v : (D i).toSubmodule := ⟨x, hx⟩
  let w := DirectSum.lof ℂ ι (fun i ↦ (D i).toSubmodule) i v
  have e : decomposition D hD w = x := DirectSum.coeLinearMap_lof _ _ _
  unfold supportedCounit
  rw [← e, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  change DirectSum.toModule ℂ ι ℂ _ w = _
  rw [show w = DirectSum.lof ℂ ι (fun i ↦ (D i).toSubmodule) i v from rfl, DirectSum.toModule_lof]
  rw [e]
  split <;> rfl

/-- The counit on the selected summands and zero on the remaining summands. -/
def localUnit (s : Finset ι) : algebra D :=
  ⟨WithConv.toConv (supportedCounit D hD s), ⟨s, fun i hi x hx ↦ by
    exact (supportedCounit_apply D hD s i x hx).trans (if_neg hi)⟩⟩

@[simp] theorem localUnit_apply (s : Finset ι) (i : ι) (x : C) (hx : x ∈ D i) :
    (localUnit D hD s : C⋆) x = if i ∈ s then Coalgebra.counit (R := ℂ) x else 0 :=
  supportedCounit_apply D hD s i x hx

include hD in
/-- Functionals agreeing on every summand of the coalgebra agree everywhere. -/
theorem ext_on_summands {f g : C⋆} (h : ∀ i x, x ∈ D i → f x = g x) : f = g := by
  apply WithConv.ext
  apply LinearMap.ext
  intro x
  have hs : (⨆ i, (D i).toSubmodule) ≤ LinearMap.ker (f.ofConv - g.ofConv) :=
    iSup_le fun i v hv ↦ LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h i v hv))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hs (by
    rw [hD.submodule_iSup_eq_top]
    trivial)))

/-- The selected counit is a two-sided identity on every functional supported there. -/
theorem localUnit_spec (s : Finset ι) (f : C⋆) (hf : SupportedOn D s f) :
    (localUnit D hD s : C⋆) * f = f ∧ f * (localUnit D hD s : C⋆) = f := by
  constructor <;> apply ext_on_summands D hD <;> intro i x hx
  · by_cases hi : i ∈ s
    · rw [mul_congr_on (D i) (f' := 1) (g' := f)
        (fun y hy ↦ (localUnit_apply D hD s i y hy).trans (if_pos hi))
        (fun _ _ ↦ rfl) hx, one_mul]
    · have h := (hf.mul_left D (localUnit D hD s : C⋆)) i hi x hx
      exact h.trans (hf i hi x hx).symm
  · by_cases hi : i ∈ s
    · rw [mul_congr_on (D i) (f' := f) (g' := 1) (fun _ _ ↦ rfl)
        (fun y hy ↦ (localUnit_apply D hD s i y hy).trans (if_pos hi)) hx, mul_one]
    · exact (hf.mul_right D (localUnit D hD s : C⋆) i hi x hx).trans (hf i hi x hx).symm

include hD in
/-- The left factor of a convolution product is used only on the supporting
coalgebra summands of the right factor. -/
theorem mul_eq_of_left_eq_on (s : Finset ι) {f : C⋆} (hf : SupportedOn D s f) (p r : C⋆)
    (h : ∀ i ∈ s, ∀ x ∈ D i, p x = r x) : p * f = r * f := by
  apply ext_on_summands D hD
  intro i x hx
  by_cases hi : i ∈ s
  · exact mul_congr_on (D i) (h i hi) (fun _ _ ↦ rfl) hx
  · exact (hf.mul_left D p i hi x hx).trans (hf.mul_left D r i hi x hx).symm

/-- Each compact local identity is central in the full convolution algebra. -/
theorem localUnit_comm (s : Finset ι) (f : C⋆) :
    (localUnit D hD s : C⋆) * f = f * (localUnit D hD s : C⋆) := by
  apply ext_on_summands D hD
  intro i x hx
  let e := (localUnit D hD s : C⋆)
  by_cases hi : i ∈ s
  · have he (y : C) (hy : y ∈ D i) : e y = (1 : C⋆) y :=
      (localUnit_apply D hD s i y hy).trans (if_pos hi)
    rw [mul_congr_on (D i) he (fun _ _ ↦ rfl) hx, one_mul,
      mul_congr_on (D i) (fun _ _ ↦ rfl) he hx, mul_one]
  · have he (y : C) (hy : y ∈ D i) : e y = (0 : C⋆) y :=
      (localUnit_apply D hD s i y hy).trans (if_neg hi)
    rw [mul_congr_on (D i) he (fun _ _ ↦ rfl) hx, zero_mul,
      mul_congr_on (D i) (fun _ _ ↦ rfl) he hx, mul_zero]

theorem localUnit_idempotent (s : Finset ι) :
    localUnit D hD s * localUnit D hD s = localUnit D hD s :=
  Subtype.ext (localUnit_spec D hD s _ (fun i hi x hx ↦
    (localUnit_apply D hD s i x hx).trans (if_neg hi))).1

end LocalUnits

end ClassicalFPP.CompactHecke

