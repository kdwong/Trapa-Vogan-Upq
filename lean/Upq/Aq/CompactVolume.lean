import Upq.Aq.ExteriorVolume
import Upq.Aq.CompactMaximum

/-! # The exterior line of the compact nilradical -/

noncomputable section
open ClassicalFPP ClassicalFPP.LieCochain Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Parabolic
open Rows
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {p q : ℕ} {J : Columns} {G : UnitaryPair p q} (P : Parabolic G J)
local notation "𝔨" => compactLie G
set_option quotPrecheck false
local notation "𝔳" => (𝔨 ⧸ P.compactLevi.toSubmodule)
local notation "𝓘" => Fin (p+q)

def compactRad : P.compactPart →ₗ[ℂ] (𝔳) :=
  P.compactLevi.toSubmodule.mkQ.comp (P.compactPart.subtype.codRestrict
    (compactLie G).toSubmodule (fun v ↦ v.property.2))

theorem compactRad_injective : Function.Injective P.compactRad := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  let y : compactLie G := ⟨v.val,v.property.2⟩
  have h := (P.mem_compactLevi y).mp ((Submodule.Quotient.mk_eq_zero _).mp hv)
  have he := (P.levi_entries _).mp h
  have hr := (P.radical_iff _).mp v.property.1
  apply Subtype.ext
  apply G.coords.lie.injective
  change G.coords.lie v.val = G.coords.lie 0
  rw [map_zero]
  ext i j
  by_cases e : P.layout.block i = P.layout.block j
  · exact hr _ _ (not_lt.mpr e.ge)
  exact he _ _ e

def compactAction (x : P.compactLevi) : Module.End ℂ P.compactPart :=
  (LieAlgebra.ad ℂ G.g x.val.val).restrict (by
    intro y hy
    refine ⟨?_,(compactLie G).lie_mem x.val.property hy.2⟩
    obtain ⟨z,rfl⟩ := hy.1
    exact ⟨_,P.N.radical_action (P.into (P.inLevi x)) z⟩)

theorem compactRad_action (x : P.compactLevi) (v : P.compactPart) :
    P.compactRad (P.compactAction x v) = quotientAdjointLieHom P.compactLevi x (P.compactRad v) :=
  rfl

def compactTrace (d : 𝓘 → ℂ) :=
  ∑ a : P.layout.compactRoots, (d a.val.1 - d a.val.2)

theorem compactTrace_eq (x : P.compactLevi) :
    P.compactTrace (G.coords.lie x.val.val).diag =
      LinearMap.trace ℂ P.compactPart (P.compactAction x) := by
  let c := Central.coordinates G.coords.lie P.layout.compactRoot _ P.compactPart_iff
  rw [← LinearMap.trace_conj' _ c,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ P.layout.compactRoots),
    LinearMap.toMatrix_eq_toMatrix',Matrix.trace]
  refine sum_congr rfl fun a _ ↦ ?_
  change _ = c.conj (P.compactAction x) (Pi.single a 1) a
  rw [LinearEquiv.conj_apply_apply]
  change _ = G.coords.lie ⁅x.val.val,(c.symm (Pi.single a 1)).val⁆ a.val.1 a.val.2
  rw [G.coords.lie.map_lie,show G.coords.lie (c.symm (Pi.single a 1)).val = _ from
    Central.coordinates_symm G.coords.lie _ _ P.compactPart_iff a,
    LieRing.of_associative_ring_bracket,Matrix.sub_apply,Matrix.mul_single_apply_same,
    Matrix.single_mul_apply_same,mul_one,one_mul]
  rfl

theorem compactVolume :
    ∃ a : ⋀[ℂ]^P.N.degree (𝔳), a ≠ 0 ∧
      ∀ x : P.compactLevi, relativeExteriorAction P.compactLevi P.N.degree x a =
        P.compactTrace (G.coords.lie x.val.val).diag • a :=
  volume_of_injection rfl P.compactRad_injective P.compactAction
    (quotientAdjointLieHom P.compactLevi) P.compactRad_action _ P.compactTrace_eq

end Upq.Aq.Parabolic
end
