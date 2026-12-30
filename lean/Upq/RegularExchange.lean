import Upq.Sample
import Upq.Travel

/-! # Rational dependence of an exchange on its displacement -/

noncomputable section
open Filter LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Upq.Specialization
variable {n d : ℕ} {M : Space (n+1)} {L : Space n} {η u v : Weight n} {a c b : ℤ}
    {t : Fin n → ℝ} {A : Order n}

variable {s : ℕ → ℝ} {z : ℝ}

theorem regular_eigen (g : ℕ) (r : ℝ) (hs : Scalar (fun q ↦ (s q:ℂ)) z)
    (hz : 0 < z+g/2+1) :
    Scalar (fun q ↦ (eigenScalar g (s q) r:ℂ)) (eigenScalar g z r) := by
  unfold eigenScalar
  split
  · rename_i e
    generalize e.choose = l
    induction l with
    | zero => simp only [scalar_zero]; exact Scalar.const _
    | succ k ih =>
      have he : (z:ℂ) + (g:ℂ)/2 + ((k:ℂ)+1) ≠ 0 := by
        have h : z+(g:ℝ)/2+((k:ℝ)+1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        simpa using Complex.ofReal_ne_zero.mpr h
      simp only [scalar_succ,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_add,
        Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat,div_eq_mul_inv]
      exact ih.mul (((hs.sub (Scalar.const _)).sub (Scalar.const _)).mul
        (((hs.add (Scalar.const _)).add (Scalar.const _)).inv (by simpa only [div_eq_mul_inv] using he)))
  · exact Scalar.const _

namespace Space

theorem regular_exchange {N : Space n} {x : N.V} {f : ℕ → N.V}
    (γ : Weight n) (i j : Fin n) (hs : Scalar (fun q ↦ (s q:ℂ)) z)
    (hz : 0 < z+diff γ i j/2+1) (hf : Regular f x) :
    Regular (fun q ↦ N.exchange γ i j (s q) (f q)) (N.exchange γ i j z x) := by
  simp only [exchange,Hermitian.spectral_apply]
  refine Regular.sum (b := fun k q ↦ _) (fun k _ ↦ ?_)
  exact Regular.smul (regular_eigen _ _ hs hz)
    (hf.map ((innerₛₗ ℂ _).smulRight _))

theorem regular_travel {s : ℕ → Fin n → ℝ} {x : M.V} {f : ℕ → M.V}
    (hs : ∀ i, Scalar (fun q ↦ (s q i:ℂ)) (t i))
    (hf : Regular f x) (w : List (Fin n))
    (ht : ∀ i ∈ w, 0 < t i + diff (frontWeight η b) 0 i.succ / 2 + 1) :
    Regular (fun q ↦ M.travel η b (s q) w (f q)) (M.travel η b t w x) := by
  induction w generalizing f x with
  | nil => exact hf
  | cons i w ih =>
    simp only [travel,Module.End.mul_apply]
    exact ih (regular_exchange _ _ _ (hs i) (ht i List.mem_cons_self) hf)
      (fun j hj ↦ ht j (List.mem_cons_of_mem _ hj))

end Space
end Upq.Angular
