import Upq.ConeOutside
import Upq.ConeLines

/-! # Reflection through the final simple root -/

noncomputable section
open ClassicalFPP Equiv Module
namespace Upq.Angular.Cone
open Aq.Pf Aq.Pf.Isotropic
variable {p n : ℕ} {G : UnitaryPair p n} {M : Representations.{0} G.pair}
    {γ : Weight n} {ν μ : Fin n → ℝ} {σ : Perm (Fin n)} {a : Axes p n} {i : Fin n}
    {B : Metric M.V} {f g : M.V →ₗ[ℂ] ℂ} {u : ℕ → ℕ → ℂ}

open Transposition.Frame

theorem unchanged (a : Axes p n) (hi : (σ.symm i).val + 1 = n) (he : ∀ j, j ≠ i → μ j = ν j)
    {x : AllSlots n (p-n)} (hx : joined σ x ≠ 2*n+1) :
    lineWeight (p-n) σ γ μ x = lineWeight (p-n) σ γ ν x := by
  rcases x with (j|j)|k
  · have hn : j ≠ i := by
      rintro rfl
      exact hx (by rw [joined,if_neg (by simp only [Isotropic.level]; omega)])
    simp only [lineWeight,Fibre.holomorphic a,Axes.hol,he j hn]
  · have hn : j ≠ i := by
      rintro rfl
      exact hx (by rw [joined,if_neg (by simp only [Isotropic.level]; omega)])
    simp only [lineWeight,Fibre.antiholomorphic a,Axes.anti,he j hn]
  rfl

theorem reflect_character (F : G.Flag M γ ν σ) (hp : n ≤ p)
    (hi : (σ.symm i).val + 1 = n) (hm : μ i = -ν i) (he : ∀ j, j ≠ i → μ j = ν j)
    (hc : CompactAction (block M F.a i) B) (hu : Solution (p-n) (γ i) (ν i) u)
    (hg : Scales (block M F.a i) F.ev u g) :
    Transposition.Frame.Character (Isotropic.level σ) (lineWeight (p-n) σ γ μ) (Axial.units F.a G M) g := by
  have ht : Terminal M F.a i (γ i) (μ i) g := by
    rw [hm]
    exact (terminal F hp hi).reflect hc hu hg
  constructor
  · intro x v
    by_cases hx : joined σ x = 2*n+1
    · exact ht.inside_diag hp hi (inside hi hx) v
    rw [unchanged F.a hi he hx]
    exact hg.outside_diag hc hi (character F) hx v
  intro x y hn hl v
  rcases common_after hn hl with h|⟨hx,hy⟩
  · exact hg.outside_off hc hi (character F) h v
  exact ht.inside_off hp hi (inside hi hx) (inside hi hy) hn hl v

open CategoryTheory

theorem reflection {N : Representations.{0} G.pair} (F : G.Flag M γ ν σ) (H : G.Flag N γ μ σ)
    (ha : F.a = H.a) (hp : n ≤ p) (hi : (σ.symm i).val + 1 = n)
    (hm : μ i = -ν i) (he : ∀ j, j ≠ i → μ j = ν j)
    (hc : CompactAction (block M F.a i) B) (hu : Solution (p-n) (γ i) (ν i) u) :
    ∃ φ : M ⟶ N, ∀ v, (∀ k l, block M F.a i k l v = 0) →
      H.ev (Representations.linearMap φ v) = u 0 0 * F.ev v := by
  obtain ⟨g,hg⟩ := exists_scales (block M F.a i) F.ev u
  have e := reflect_character F hp hi hm he hc hu hg
  rw [ha] at e
  obtain ⟨φ,hφ⟩ := map_of_character H e
  exact ⟨φ,fun v hv ↦ (LinearMap.congr_fun hφ v).trans (hg.on_trivial hv)⟩

end Upq.Angular.Cone
end
