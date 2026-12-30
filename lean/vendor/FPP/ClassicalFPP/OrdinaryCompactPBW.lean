import ClassicalFPP.RelativePBWLeft
import ClassicalFPP.RelativePBWInductionEmbedding

/-! The Poincaré–Birkhoff–Witt decomposition for the parabolic and compact
tangent algebras used in ordinary induction. -/

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "inc" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- When the parabolic and compact Lie algebras span the ambient Lie
algebra, the products of their enveloping algebras, in that order, span
the ambient enveloping algebra. -/
theorem enveloping_products_span_of_sup_eq_top (p k : LieSubalgebra ℂ g)
    (h : p.toSubmodule ⊔ k.toSubmodule = ⊤) :
    Submodule.span ℂ (Set.range fun uv : U p × U k ↦
      inc p.incl uv.1 * inc k.incl uv.2) = ⊤ := by
  classical
  obtain ⟨q, qk, hc, _, f, hf⟩ := exists_relativePBWComplements p k h
  let ι := Module.Free.ChooseBasisIndex ℂ q
  let ιp := Module.Free.ChooseBasisIndex ℂ p
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder ιp := IsWellOrder.linearOrder WellOrderingRel
  let b := Module.Free.chooseBasis ℂ q
  let bp := Module.Free.chooseBasis ℂ p
  let e := relativeLeftPBWCoordinates p hc b bp
  let S := Submodule.span ℂ (Set.range fun uv : U p × U k ↦ inc p.incl uv.1 * inc k.incl uv.2)
  let j (i : ι) : k := f.symm (b i)
  have hj : (fun i ↦ k.incl (j i)) = fun i ↦ (b i : g) := by
    funext i
    change ((f.symm (b i) : k) : g) = (b i : g)
    simpa only [j, f.apply_symm_apply] using (hf (f.symm (b i))).symm
  have hm (a : ι →₀ ℕ) : ∃ v : U k,
      inc k.incl v = envelopingAntipode (complementPBWMonomial b a) := by
    let v := pbwMonomial ℂ k j (a.toMultiset.sort (· ≤ ·))
    refine ⟨envelopingAntipode v, ?_⟩
    have he : inc k.incl v = complementPBWMonomial b a := by
      rw [show inc k.incl v = _ from map_pbwMonomial ℂ k.incl j _, hj]
    rw [← envelopingAntipode_natural, he]
  have hsingle (a : ι →₀ ℕ) (u : U p) : e.symm (Finsupp.single a u) ∈ S := by
    obtain ⟨v, hv⟩ := hm a
    have he := relativeLeftPBWCoordinates_factor p hc b bp a u
    change e (inc p.incl u * envelopingAntipode (complementPBWMonomial b a)) = _ at he
    rw [← hv] at he
    rw [← he, e.symm_apply_apply]
    exact Submodule.subset_span ⟨(u, v), rfl⟩
  have hall (c : (ι →₀ ℕ) →₀ U p) : e.symm c ∈ S := by
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact S.zero_mem
    | add c d hc hd => rw [map_add]; exact S.add_mem hc hd
    | single a u => exact hsingle a u
  exact eq_top_iff.mpr (fun x _ ↦ by simpa only [e.symm_apply_apply] using hall (e x))

end ClassicalFPP.OrdinaryInduction
