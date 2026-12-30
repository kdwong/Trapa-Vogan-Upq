import ClassicalFPP.LowestWeightCentralCharacter
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.PositiveCartan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [IsKilling ℂ g] (C : PositiveCartan g)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "iso" => TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ
local notation "p" => positiveRootSubalgebra C.h C.positiveElement
local notation "n" => C.negativeNilradical

/-- The Borel subalgebra opposite to the chosen positive system. -/
abbrev negativeBorel := nonnegativeRootSubalgebra C.h (-C.positiveElement)

local notation "b" => C.negativeBorel

theorem negativeBorel_toSubmodule :
    (b).toSubmodule = C.h.toSubmodule ⊔ (n).toSubmodule := by
  apply nonnegative_rootSubalgebra_eq_cartan_sup_positive
  intro a ha he
  by_contra hz
  let w : Weight ℂ C.h g := ⟨a, ha⟩
  have hw : w.IsNonZero := fun h ↦ hz (DFunLike.coe_injective h)
  let α : C.h.root := ⟨w, by simpa [LieSubalgebra.root] using hw⟩
  apply C.regular α
  change (a C.positiveElement).re = 0
  simpa only [map_neg, Complex.neg_re, neg_eq_zero] using he

theorem cartan_le_negativeBorel : C.h ≤ b := show C.h.toSubmodule ≤ (b).toSubmodule by
  rw [C.negativeBorel_toSubmodule]
  exact le_sup_left

theorem negativeNilradical_le_negativeBorel : n ≤ b := show (n).toSubmodule ≤ (b).toSubmodule by
  rw [C.negativeBorel_toSubmodule]
  exact le_sup_right

local notation "h₀" => LieSubalgebra.ofLe C.cartan_le_negativeBorel
local notation "n₀" => LieSubalgebra.ofLe C.negativeNilradical_le_negativeBorel

theorem negativeBorel_isCompl_positive : IsCompl (p).toSubmodule (b).toSubmodule :=
  isCompl_positive_nonpositive_rootSubalgebra C.h C.positiveElement

private theorem negativeBorel_cartan_isCompl_radical : IsCompl (h₀).toSubmodule (n₀).toSubmodule := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro x hx hy
    apply Subtype.ext
    exact Submodule.disjoint_def.mp
      (disjoint_cartan_positive_rootSubalgebra C.h (-C.positiveElement)) (x : g)
      ((LieSubalgebra.mem_ofLe _ x).mp hx) ((LieSubalgebra.mem_ofLe _ x).mp hy)
  · apply codisjoint_iff.mpr
    apply top_unique
    intro x _
    have hx : (x : g) ∈ (b).toSubmodule := x.property
    rw [C.negativeBorel_toSubmodule] at hx
    obtain ⟨H, hH, N, hN, hsum⟩ := Submodule.mem_sup.mp hx
    let u := C.h.inclusion C.cartan_le_negativeBorel ⟨H, hH⟩
    let v := (n).inclusion C.negativeNilradical_le_negativeBorel ⟨N, hN⟩
    exact Submodule.mem_sup.mpr ⟨u, (LieSubalgebra.mem_ofLe _ u).mpr hH,
      v, (LieSubalgebra.mem_ofLe _ v).mpr hN, Subtype.ext hsum⟩

/-- Ordered Poincaré–Birkhoff–Witt multiplication with the negative root
factor last. -/
def lowestWeightPBWEquiv : U p ⊗[ℂ] (U C.h ⊗[ℂ] U n) ≃ₗ[ℂ] U g :=
  (TensorProduct.congr (LinearEquiv.refl ℂ (U p))
    ((TensorProduct.congr
      (iso (LieSubalgebra.equivOfLe C.cartan_le_negativeBorel)).toLinearEquiv
      (iso (LieSubalgebra.equivOfLe C.negativeNilradical_le_negativeBorel)).toLinearEquiv).trans
        (LieSubalgebra.mulEquiv h₀ n₀ C.negativeBorel_cartan_isCompl_radical))).trans
      (LieSubalgebra.mulEquiv p b C.negativeBorel_isCompl_positive)

private theorem enveloping_include_through_negativeBorel
    {s : LieSubalgebra ℂ g} (hs : s ≤ b) (a : U s) :
    inc (b).incl (inc (LieSubalgebra.ofLe hs).incl (iso (LieSubalgebra.equivOfLe hs) a)) =
      inc s.incl a := by
  have h : (b).incl.comp ((LieSubalgebra.ofLe hs).incl.comp
      (LieSubalgebra.equivOfLe hs).toLieHom) = s.incl := by
    apply LieHom.ext
    intro x
    rfl
  have he := congrArg (fun f : s →ₗ⁅ℂ⁆ g ↦ inc f) h
  rw [TauCeti.UniversalEnvelopingAlgebra.map_comp,
    TauCeti.UniversalEnvelopingAlgebra.map_comp] at he
  exact DFunLike.congr_fun he a

set_option maxHeartbeats 390000 in
@[simp] theorem lowestWeightPBWEquiv_tmul (a : U p) (v : U C.h) (w : U n) :
    C.lowestWeightPBWEquiv (a ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w)) =
      inc (p).incl a * (inc C.h.incl v * inc (n).incl w) := by
  simp only [lowestWeightPBWEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LieSubalgebra.mulEquiv_tmul, map_mul, AlgEquiv.coe_toLinearEquiv]
  exact congrArg (fun t : U g ↦ inc (p).incl a * t)
    (congrArg₂ (· * ·)
      (C.enveloping_include_through_negativeBorel C.cartan_le_negativeBorel v)
      (C.enveloping_include_through_negativeBorel C.negativeNilradical_le_negativeBorel w))

end ClassicalFPP.PositiveCartan

