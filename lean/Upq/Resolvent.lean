import Upq.ContinuousInverse
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! # A Hermitian form multiplied by a resolvent -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {H G P R D : Module.End ℂ V}

theorem symmetric_resolvent (hp : (H * P).IsSymmetric) (hd : (H * D).IsSymmetric)
    (hr : ∀ x, D (R x) = x) :
    (H * P * (R * P)).IsSymmetric := by
  intro x y
  rw [Module.End.mul_apply, hp]
  have e := hd (R (P x)) (R (P y))
  simp only [Module.End.mul_apply,hr] at e
  change ⟪R (P x), H (P y)⟫_ℂ = _
  rw [← e]
  exact hp x (R (P y))

/-- Compactify $d\geq 0$ by writing $d=b/a$. -/
theorem pencil_onto {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hg : ∀ d : ℝ, 0 ≤ d → Function.Surjective ⇑(G + (d : ℂ) • (1 : Module.End ℂ V))) :
    Function.Surjective ⇑((a : ℂ) • G + (b : ℂ) • (1 : Module.End ℂ V)) := by
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  intro x
  obtain ⟨y,hy⟩ := hg (b/a) (div_nonneg hb ha.le) ((a : ℂ)⁻¹ • x)
  refine ⟨y,?_⟩
  have he := congrArg (fun z ↦ (a : ℂ) • z) hy
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    smul_add, smul_smul, Complex.ofReal_div, mul_inv_cancel₀ hn,one_smul,
    mul_div_cancel₀ _ hn] at he ⊢
  exact he

variable [FiniteDimensional ℂ V]

theorem resolvent_onto {m a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hg : ∀ d : ℝ, 0 ≤ d → Function.Surjective ⇑(G + (d : ℂ) • (1 : Module.End ℂ V)))
    (he : ∀ d : ℝ, 0 ≤ d → Function.Surjective ⇑(P + ((m+d : ℝ) : ℂ) • (G + (d : ℂ) • (1 : Module.End ℂ V))))
    (hr : ∀ x, ((a : ℂ) • G + (b : ℂ) • (1 : Module.End ℂ V)) (R x) = x) :
    Function.Surjective ⇑((a : ℂ)^2 • (R * P) +
      ((m*a+b : ℝ) : ℂ) • (1 : Module.End ℂ V)) := by
  have hn := Complex.ofReal_ne_zero.mpr ha.ne'
  let L := (a : ℂ) • G + (b : ℂ) • (1 : Module.End ℂ V)
  have hi : Function.Injective L := LinearMap.injective_iff_surjective.mpr (pencil_onto ha hb hg)
  intro x
  obtain ⟨y,hy⟩ := he (b/a) (div_nonneg hb ha.le) (((a : ℂ)^2)⁻¹ • L x)
  refine ⟨y,hi ?_⟩
  have eq := congrArg (fun z ↦ (a : ℂ)^2 • z) hy
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,
    smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hn),one_smul] at eq
  rw [← eq]
  simp only [LinearMap.add_apply,LinearMap.smul_apply, Module.End.one_apply,
    Module.End.mul_apply, map_add, map_smul, show ∀ z, L (R z) = z from hr]
  simp only [L,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,smul_add,smul_smul]
  push_cast
  rw [show (a : ℂ)^2 * (m+b/a) = (m*a+b)*a by field_simp,
      show (a : ℂ)^2 * ((m+b/a)*(b/a)) = (m*a+b)*b by field_simp]

end Upq.Hermitian
