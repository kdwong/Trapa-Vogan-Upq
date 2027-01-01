import Upq.Aq.FibreSupport
import Upq.Aq.RealTensor
import Upq.Aq.RealPermutation
import Upq.Aq.RealDifferential
import Upq.Aq.MetricOrthogonal

/-! # Construction of all integral principal series by exterior tensor products -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {a : Axial p q h} {δ : ℤ} {y : AllSlots q h → ℤ}

private theorem step_coeff (σ : Perm (Fin q)) (hx : Antitone (remaining p x))
    (hy : Antitone (remaining p y)) (hd : δ = 1 ∨ δ = -1) (s : AllSlots q h → Bool)
    (hs : x + WeylTensor.shift δ s = y) :
    0 < (numerator blocks x * exterior δ (∑ i, (s i).toNat)).coeff y := by
  have hc (t : AllSlots q h → Bool) : (numerator blocks (x + WeylTensor.shift δ t)).coeff y =
      if x + WeylTensor.shift δ t = y then 1 else 0 := by
    refine regular_coefficient (offset_regular p σ) ?_ (regular σ hy)
    intro i j he h
    have hv := (regular σ hx).2 i j he h
    rcases hd with rfl|rfl <;> cases h₁ : t i <;> cases h₂ : t j <;>
      simp only [Pi.add_apply,WeylTensor.shift,h₁,h₂,Bool.toNat_true,Bool.toNat_false] <;> omega
  rw [pieri,← sum_filter,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  refine sum_pos' (fun t _ ↦ ?_) ⟨s,by simp,?_⟩
  · rw [hc]
    split <;> decide
  rw [hc,if_pos hs]
  decide

theorem Realized.step (T : Exterior G) (hX : Realized G a σ x)
    (hx : Antitone (remaining p x)) (hy : Antitone (remaining p y))
    (hd : δ = 1 ∨ δ = -1) (s : AllSlots q h → Bool) (hs : x + WeylTensor.shift δ s = y) :
    Realized G a σ y := by
  obtain ⟨M,A,hM,⟨H⟩⟩ := hX
  obtain ⟨W,hW,hw⟩ := wedge_exists (G := G) hd (∑ i, (s i).toNat)
  have hY := exterior_acts T W hw hd hM
  obtain ⟨J⟩ := Transfer.tensor W H
  obtain ⟨hD,hc⟩ := signed_weights a (Fibre.standard_integral p σ x)
    (Fibre.standard_character p σ x) hd hw
  apply J.realized hD hc hY hy
  rw [mul_right_comm,fibre_numerator σ hx]
  exact (step_coeff σ hx hy hd s hs).ne'

theorem Realized.line (hp : q+h = p) (a : Axial p q h) (σ : Perm (Fin q))
    (hx : remaining p x = 0) : Realized G a σ x := by
  obtain rfl : h = p-q := by omega
  obtain ⟨T,b,C,P,hC⟩ := Upq.External.compactModel G (by omega) (angular p x)
  obtain ⟨A,hA⟩ := finite_principal hC (radial x) σ
  obtain ⟨H⟩ := line_realizes (hC.induced (radial x) σ) hx
  exact ⟨_,A,hA,H.change a⟩

/-- Subtract one from each positive entry and add one to each negative
entry. Each of the two intermediate weights remains dominant. -/
theorem Realized.all (T : Exterior G) (hp : q+h = p) (a : Axial p q h)
    (σ : Perm (Fin q)) (hx : Antitone (remaining p x)) : Realized G a σ x := by
  suffices ∀ n : ℕ, ∀ z : AllSlots q h → ℤ, Antitone (remaining p z) →
      (∀ i, (remaining p z i).natAbs ≤ n) → Realized G a σ z from
    this (∑ i, (remaining p x i).natAbs) x hx (fun i ↦ single_le_sum
      (f := fun i ↦ (remaining p x i).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i))
  intro n
  induction n with
  | zero =>
    intro z _ hz
    exact Realized.line hp a σ (funext fun i ↦ by have := hz i; simp_all)
  | succ n ih =>
    intro z hz hb
    let u : AllSlots q h → Bool := Sum.elim (fun _ ↦ false) (fun i ↦ decide (0 < remaining p z i))
    let v : AllSlots q h → Bool := Sum.elim (fun _ ↦ false) (fun i ↦ decide (remaining p z i < 0))
    let y := z - WeylTensor.shift 1 u
    let x := y - WeylTensor.shift (-1) v
    have hy (i) : remaining p y i = remaining p z i - if 0 < remaining p z i then 1 else 0 := by
      change y (.inr i) - ((p:ℤ)-1-i.val) = _
      by_cases h : 0 < remaining p z i <;> simp [y,WeylTensor.shift,u,h] <;>
        simp only [remaining]
      all_goals omega
    have he (i) : remaining p x i = remaining p y i + if remaining p z i < 0 then 1 else 0 := by
      change x (.inr i) - ((p:ℤ)-1-i.val) = _
      by_cases h : remaining p z i < 0 <;> simp [x,WeylTensor.shift,v,h] <;>
        simp only [remaining]
      all_goals omega
    have ha : Antitone (remaining p y) := by
      intro i j hij
      rw [hy,hy]
      have := hz hij
      split_ifs <;> omega
    have hax : Antitone (remaining p x) := by
      intro i j hij
      rw [he,he,hy,hy]
      have := hz hij
      split_ifs <;> omega
    have hc : Realized G a σ x := by
      apply ih x hax
      intro i
      rw [he,hy]
      have := hb i
      split_ifs <;> omega
    exact (hc.step T hax ha (.inr rfl) v (sub_add_cancel _ _)).step T ha hz (.inl rfl) u
        (sub_add_cancel _ _)

end Upq.Aq.Pf.Isotropic
end
