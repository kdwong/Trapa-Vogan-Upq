import Upq.Aq.IsotropicPairing
import Upq.InductionSpace

/-! # Haar measure in the compact realization of a principal series -/

noncomputable section
open ClassicalFPP Equiv Finset
open scoped ComplexConjugate TensorProduct Classical
namespace Upq.Aq.Pf.Isotropic
open Angular Chamber
variable {p n h : ℕ} {G : UnitaryPair p n} {σ : Perm (Fin n)}
    {γ : Weight n} {ν : Fin n → ℝ} {T M N : Representations.{0} G.pair}

open RationalComodule Representations
variable {a : Axes p n} {τ : Perm (Fin n)} {μ : Fin n → ℝ}
  (H : Induced a σ (lineAction (p-n) σ γ ν) M)
  (J : Induced a τ (lineAction (p-n) τ γ μ) N)

open MeasureTheory TopologicalSpace
namespace Induced

def picture : Picture G M γ := ⟨H.ev,pairing H.ev H.ev,H.positive⟩

theorem averaged : H.picture.Averaged := by
  let m := Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts G.K)
  let _ : m.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  refine ⟨m,⟨Measure.haarMeasure_self⟩,fun x y ↦ ?_⟩
  let b := G.context.conjugation.coordinate.equiv (coefficient M H.ev x) * coefficient M H.ev y
  have he : (fun k ↦ conj (H.picture.value x k) * H.picture.value y k) =
      fun k ↦ (G.points k).ofConv b := by
    funext k
    have hc (u : ℂ ⊗[ℝ] G.A₀) :
        (G.points k).ofConv (G.context.conjugation.coordinate.equiv u) =
          conj ((G.points k).ofConv u) := by
      conv_rhs => rw [← G.real k,CoordinateConjugation.point_apply,Complex.conj_conj]
    dsimp only [b]
    rw [map_mul,hc,coefficient_point,coefficient_point]
    rfl
  rw [he]
  exact ⟨(G.continuous b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),rfl⟩

variable {W : Type} [AddCommGroup W] [Module ℂ W] {E : Compact.Action p n W} {f : W →ₗ[ℂ] ℂ}

theorem character_levi :
    LeviMap a E (lineAction (p-n) σ γ ν) f ↔ Axes.Levi a E γ f := by
  constructor
  · exact trivial_levi (L := Space.unitType (p-n)) (LinearEquiv.refl ℂ ℂ) (fun _ _ _ ↦ rfl)
  intro hl
  constructor
  · intro i w
    rw [lineAction,Fibre.paired_action (p := p) a]
    exact hl.1 i w
  exact fun i j w ↦ hl.2 i j w

theorem compact_line : Axes.CompactInduction a (G.units M) γ H.ev := by
  refine ⟨character_levi.mp H.levi,fun W _ _ _ E hr f hf ↦ H.compact W E hr f
    (character_levi.mpr hf)⟩

theorem compact_equivalence :
    ∃ e : M.V ≃ₗ[ℂ] N.V, Compact.Intertwines (G.units M) (G.units N) e.toLinearMap ∧
      J.ev.comp e.toLinearMap = H.ev := by
  have hm := (G.differential_decomposition M).1
  have hn := (G.differential_decomposition N).1
  obtain ⟨u,⟨hu,eu⟩,_⟩ := J.lift hm H.ev (character_levi.mpr H.compact_line.1)
  obtain ⟨v,⟨hv,ev⟩,_⟩ := H.lift hn J.ev (character_levi.mpr J.compact_line.1)
  have h₁ : v.comp u = LinearMap.id := by
    apply H.unique hm (hv.comp hu) (fun _ _ ↦ rfl)
    rw [← LinearMap.comp_assoc,ev,eu,LinearMap.comp_id]
  have h₂ : u.comp v = LinearMap.id := by
    apply J.unique hn (hu.comp hv) (fun _ _ ↦ rfl)
    rw [← LinearMap.comp_assoc,eu,ev,LinearMap.comp_id]
  exact ⟨LinearEquiv.ofLinearMap u v h₂ h₁,hu,eu⟩

end Induced

end Upq.Aq.Pf.Isotropic
end
