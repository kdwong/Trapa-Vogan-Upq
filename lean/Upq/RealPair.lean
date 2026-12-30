import Upq.GramQuotient
import Mathlib.Tactic.Ring

/-! # Real parts of compact Hermitian forms -/

noncomputable section
open LinearMap
open scoped InnerProductSpace
namespace Upq.Hermitian

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {S : Submodule ℂ V} {T : Submodule ℂ W} {H K B C D : Module.End ℂ V}
    {J Q : Module.End ℂ W} {F : V →ₗ[ℂ] W} {m : ℝ}

def pairRe (H : Module.End ℂ V) (p q : V) := (⟪H p,q⟫_ℂ).re
def square (H : Module.End ℂ V) (p : V) := pairRe H p p
def SymmetricOn (S : Submodule ℂ V) (H : Module.End ℂ V) :=
  ∀ p ∈ S, ∀ q ∈ S, ⟪H p,q⟫_ℂ = ⟪p,H q⟫_ℂ

variable {p q : V}

theorem SymmetricOn.real (h : SymmetricOn S H) (hp : p ∈ S) (hq : q ∈ S) :
    pairRe H p q = pairRe H q p := by
  rw [pairRe,pairRe,h _ hp _ hq,← inner_conj_symm p (H q),Complex.conj_re]

theorem SymmetricOn.sub (h : SymmetricOn S H) (hp : p ∈ S) (hq : q ∈ S) :
    square H (p-q) = square H p + square H q - 2*pairRe H q p := by
  have e := h.real hp hq
  simp only [square,pairRe,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re] at e ⊢
  linarith

theorem SymmetricOn.sub_smul (h : SymmetricOn S H) (hp : p ∈ S) (hq : q ∈ S) (m : ℝ) :
    square H (p-(m:ℂ) • q) =
    square H p + m^2*square H q - 2*m*pairRe H p q := by
  rw [h.sub hp (S.smul_mem (m:ℂ) hq),h.real (S.smul_mem (m:ℂ) hq) hp]
  simp only [square,pairRe,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  ring

theorem pairRe_add (H : Module.End ℂ V) (p q r : V) :
    pairRe H (p+q) r = pairRe H p r + pairRe H q r := by
  rw [pairRe,pairRe,pairRe,map_add,inner_add_left,Complex.add_re]

theorem pairRe_sub (H : Module.End ℂ V) (p q r : V) :
    pairRe H (p-q) r = pairRe H p r - pairRe H q r := by
  rw [pairRe,pairRe,pairRe,map_sub,inner_sub_left,Complex.sub_re]

theorem pairRe_smul (H : Module.End ℂ V) (m : ℝ) (p q : V) :
    pairRe H ((m:ℂ) • p) q = m*pairRe H p q := by
  rw [pairRe,pairRe,map_smul,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul]

end Upq.Hermitian
