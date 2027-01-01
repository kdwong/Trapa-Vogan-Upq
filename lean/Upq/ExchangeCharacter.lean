import Upq.ExchangeOrder
import Upq.Aq.PrincipalLine

/-! # Evaluation on an induced line and the change of half-density -/

noncomputable section
open ClassicalFPP Equiv Module CategoryTheory
open scoped InnerProductSpace
namespace Upq
open Angular Angular.Transposition Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M N : Representations.{0} G.pair}
  {γ : Weight n} {ν : Fin n → ℝ} {σ τ : Perm (Fin n)} {i j : Fin n}

namespace Aq.Pf.Isotropic
open Transposition.Frame
variable {h : ℕ}

def lineWeight (h : ℕ) (σ : Perm (Fin n)) (γ : Weight n) (ν : Fin n → ℝ) : AllSlots n h → ℂ
  | .inl i => Fibre.eigenvalue h σ γ (2 • ν) i
  | .inr _ => 0

abbrev lineAction (h : ℕ) (σ : Perm (Fin n)) (γ : Weight n) (ν : Fin n → ℝ) : Units n h ℂ :=
  Fibre.principal σ γ (2 • ν) (Space.unitType h)

theorem line_diag (i : AllSlots n h) (z : ℂ) :
    lineAction h σ γ ν i i z = lineWeight h σ γ ν i * z := by
  rcases i with i|i
  · simp [lineAction,Fibre.principal,lineWeight]
  rw [lineWeight,zero_mul]; rfl

theorem line_off (i j : AllSlots n h) (hn : i ≠ j) (z : ℂ) :
    lineAction h σ γ ν i j z = 0 := by
  rcases i with i|i <;> rcases j with j|j <;> try rfl
  simp [lineAction,Fibre.principal,show i ≠ j from fun e ↦ hn (by rw [e])]

theorem character_iff {V : Type} [AddCommGroup V] [Module ℂ V] {U : Units n h V}
    {f : V →ₗ[ℂ] ℂ} :
    Fibre.Map σ U (lineAction h σ γ ν) f ↔
    Frame.Character (level σ) (lineWeight h σ γ ν) U f := by
  constructor
  · intro H
    exact ⟨fun i v ↦ (H i i le_rfl v).trans (line_diag i _),
      fun i j hn he v ↦ (H i j he v).trans (line_off i j hn _)⟩
  intro H i j hij v
  by_cases he : i = j
  · subst j; rw [H.diagonal,line_diag]
  rw [H.off i j he hij,line_off i j he]

theorem line_change (a : Axes p n) (σ τ : Perm (Fin n)) (γ : Weight n) (ν : Fin n → ℝ)
    (i : AllSlots n (p-n)) :
    lineWeight _ τ γ ν i = lineWeight _ σ γ ν i - ((level τ i:ℂ) - level σ i) := by
  rcases i with (i|i)|i <;>
    simp only [lineWeight,Fibre.holomorphic a,Fibre.antiholomorphic a,Axes.hol,Axes.anti,rho,level] <;>
    push_cast <;> ring

theorem character (F : G.Flag M γ ν σ) :
    Frame.Character (level σ) (lineWeight (p-n) σ γ ν) (Axial.units F.a G M) F.ev :=
  character_iff.mp (trivial_differential F (L := Space.unitType (p-n))
    (LinearEquiv.refl ℂ ℂ) (fun _ _ _ ↦ rfl))

theorem map_of_character (F : G.Flag N γ ν τ) {f : M.V →ₗ[ℂ] ℂ}
    (hc : Frame.Character (level τ) (lineWeight (p-n) τ γ ν) (Axial.units F.a G M) f) :
    ∃ φ : M ⟶ N, F.ev.comp (Representations.linearMap φ) = f := by
  let H := trivial_induction F (L := Space.unitType (p-n))
    (LinearEquiv.refl ℂ ℂ) (fun _ _ _ ↦ rfl)
  exact H.map_of_covariant (character_iff.mpr hc)

end Aq.Pf.Isotropic
end Upq
end
