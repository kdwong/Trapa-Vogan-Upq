import Upq.RadialBlocks

/-! # Elimination at a single radial component in equation (56) -/

noncomputable section
open LinearMap
namespace Upq.Angular.Order
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Fin n → Module.End ℂ V) (K : Module.End ℂ V) (t : Fin n → ℝ)

/-- The linear factor with denominator $t_i$. -/
def radialStep (i : Fin n) : Module.End ℂ V :=
  1 - (t i:ℂ)⁻¹ • (π i * K)

def radialProduct : List (Fin n) → Module.End ℂ V
  | [] => 1
  | i::l => radialProduct l * radialStep π K t i

theorem step_apply (i : Fin n) (v : V) :
    radialStep π K t i v = v - (t i:ℂ)⁻¹ • π i (K v) := rfl

theorem radial_append (l w : List (Fin n)) :
    radialProduct π K t (l++w) = radialProduct π K t w * radialProduct π K t l := by
  induction l with
  | nil => simp [radialProduct]
  | cons i l ih => rw [List.cons_append,radialProduct,radialProduct,ih,mul_assoc]

variable {π K t} {A : Order n} {ν h d : Fin n → ℝ} {D E : Module.End ℂ V}
    {i : Fin n} {l : List (Fin n)}

theorem BlockUpper.unchanged (b : A.BlockUpper π D d) (hπ : Resolution π)
    (hi : ∀ j ∈ l, A.earlier j i) (K : Module.End ℂ V) (t : Fin n → ℝ) (r : ℝ) (v : V) :
    π i ((r:ℂ) • radialProduct π K t l v - D (radialProduct π K t l v)) =
      π i ((r:ℂ) • v - D v) := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    have hj := hi j List.mem_cons_self
    have hn : i ≠ j := Ne.symm (fun he ↦ (A.not_earlier_self _) (he ▸ hj))
    rw [radialProduct,Module.End.mul_apply,ih (fun k hk ↦ hi _ (List.mem_cons_of_mem _ hk)),
      step_apply,map_sub,map_smul,map_sub,map_smul,map_sub,map_smul,hπ.disjoint hn,
      smul_zero,sub_zero,map_sub,map_smul,b.zero hj,smul_zero,sub_zero,map_sub,map_smul]

theorem RadialBlocks.eliminate (b : A.RadialBlocks π D E K ν h)
    (r : ℝ) (ht : t i = r-ν i+h i) (hn : 0 < t i) (v : V) :
    π i ((r:ℂ) • radialStep π K t i v - E (radialStep π K t i v)) =
      π i ((r:ℂ) • v - D v) := by
  have he : (r:ℂ) - ((ν i - h i:ℝ):ℂ) = t i := by rw [ht]; push_cast; ring
  simp only [step_apply,map_sub,map_smul,b.parts.project,b.lower.diag,b.difference,
    LinearMap.add_apply,map_add]
  rw [smul_sub,smul_smul,smul_smul,sub_sub_sub_comm,← sub_smul,mul_comm (t i:ℂ)⁻¹,
    ← sub_mul,he,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hn.ne'),one_smul,sub_add_eq_sub_sub]

end Upq.Angular.Order
