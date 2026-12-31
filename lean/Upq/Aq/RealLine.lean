import Upq.Aq.RealMultiplicity
import Upq.TauCetiIsometry

/-! # The residual representation at highest weight zero -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable {a : Axial p q h} {D : Units q h V} {R : Units q h U}
  {M N : Representations.{0} G.pair} {E : Compact.Action p q W}

open scoped InnerProductSpace

theorem residual_line (hx : remaining p x = 0) :
    ∃ e : (residualSpace p x).V ≃ₗ[ℂ] ℂ, ∀ i j v, e ((residualSpace p x).E i j v) = 0 := by
  have hl : (residualSpace p x).Simple 0 := by
    have hh := residual_simple (x := x) (p := p) (by rw [hx]; exact antitone_const)
    rwa [hx] at hh
  have h1 : (1:ℂ) ∈ (Upq.Angular.Space.unitType h).weight 0 := by intro i; simp [Upq.Angular.Space.unitType]
  obtain ⟨e,u,hu⟩ := Space.External.highestCopy hl (Upq.Angular.Space.unit_simple (n := h)).rational
    h1 one_ne_zero (fun _ _ _ ↦ rfl)
  have hi : Function.Injective e.f := by
    apply (injective_iff_map_eq_zero e.f).mpr
    intro y hy
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← e.isometry,hy,inner_zero_left]
  have ho : Function.Surjective e.f := fun z ↦ ⟨(z:ℂ) • u,by rw [map_smul,hu]; exact mul_one _⟩
  exact ⟨LinearEquiv.ofBijective e.f ⟨hi,ho⟩,fun i j v ↦ (e.equiv i j v).symm⟩

theorem line_levi {a : Axial p q (p-q)} {x : AllSlots q (p-q) → ℤ}
    (e : (residualSpace p x).V ≃ₗ[ℂ] ℂ) (he : ∀ i j v, e ((residualSpace p x).E i j v) = 0)
    {f : W →ₗ[ℂ] (residualSpace p x).V}
    (hf : LeviMap a E (Fibre.standard p σ x) f) :
    Axes.Levi a E (angular p x) (e.toLinearMap.comp f) := by
  constructor
  · intro i w
    change e (f (E (Axial.upper a i) (Axial.upper a i) w + E (.inr i) (.inr i) w)) = _
    rw [hf.paired,fibre_scalar,map_smul]; rfl
  intro i j w
  change e (f (E (Axial.extra a i) (Axial.extra a j) w)) = _
  rw [hf.residual]
  exact he i j _

variable {x : AllSlots q (p-q) → ℤ}

theorem hol_raw (σ : Perm (Fin q)) (i : Fin q) :
    Axes.hol (angular p x) (radial x) σ p i = (raw p σ x (pos i):ℝ) := by
  simp only [Axes.hol,angular,radial,rho,raw,Pi.sub_apply,pos,offset]
  push_cast
  ring

theorem anti_raw (σ : Perm (Fin q)) (i : Fin q) :
    Axes.anti (angular p x) (radial x) σ p i = (raw p σ x (neg i):ℝ) := by
  simp only [Axes.anti,angular,radial,rho,raw,Pi.sub_apply,neg,offset]
  push_cast
  ring

end Upq.Aq.Pf.Isotropic
end
