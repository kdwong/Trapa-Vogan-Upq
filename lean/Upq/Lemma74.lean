import Upq.CompactFusion

/-! # Lemma 7.4. Symmetric and exterior powers

With ε = 1 the defining factors are symmetric. With ε = −1 they are
alternating. The forms are evaluated before dividing by their radicals. -/

noncomputable section
open LinearMap Equiv
open scoped InnerProductSpace
namespace Upq.Angular
variable {n d : ℕ} {A : Order n} {L : Space n} {D : Rows} {a : ℤ} {ε : ℝ}

def Space.Signed (L : Space n) (ε : ℝ) (x : (L.power d).V) :=
  ∀ i j : Fin d, i ≠ j → (ε:ℂ) • L.shuffle (swap i j) x = x

namespace Order
variable (ha : A.Presents D) (hl : L.Rational) (hp : Opposition.positive D)
    (hb : Opposition.polynomial D a) (he : ε = 1 ∨ ε = -1)
include ha hl hp hb he

theorem lemma74 {x : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ)
    (hs : L.Signed (d := d) ε x) :
    0 ≤ (⟪A.H (L.power d) (A.fused L a ε d x),x⟫_ℂ).re := by
  cases d with
  | zero => exact hp A ha L hl _ hx
  | succ d =>
    let u : (L.power (d+1)).weight A.γ := ⟨x,hx⟩
    have h := (fusion hl ha hp hb he d).nonnegative (x := u) (fun i j hij ↦ Subtype.ext (hs i j hij))
    change 0 ≤ (⟪A.H (L.power (d+1)) (Hermitian.Fusion.products (A.family hl a ε) u).val,
      u.val⟫_ℂ).re at h
    rw [products_val] at h
    exact h

theorem fused_hermitian {x y : (L.power d).V} (hx : x ∈ (L.power d).weight A.γ)
    (hy : y ∈ (L.power d).weight A.γ) (hs : L.Signed (d := d) ε x)
    (ht : L.Signed (d := d) ε y) :
    ⟪A.H (L.power d) (A.fused L a ε d x),y⟫_ℂ =
    ⟪x,A.H (L.power d) (A.fused L a ε d y)⟫_ℂ := by
  cases d with
  | zero => exact hermitian ha hl hx hy
  | succ d =>
    let u : (L.power (d+1)).weight A.γ := ⟨x,hx⟩
    let v : (L.power (d+1)).weight A.γ := ⟨y,hy⟩
    have h := (fusion hl ha hp hb he d).hermitian (x := u) (y := v)
      (fun i j hij ↦ Subtype.ext (hs i j hij)) (fun i j hij ↦ Subtype.ext (ht i j hij))
    change ⟪A.H _ (A.fused L a ε (d+1) u.val),v.val⟫_ℂ = ⟪u.val,A.H _ (A.fused L a ε (d+1) v.val)⟫_ℂ
    rw [← A.products_val hl a ε u,← A.products_val hl a ε v]
    exact h

end Order
end Upq.Angular
