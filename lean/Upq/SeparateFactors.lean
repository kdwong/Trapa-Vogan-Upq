import Upq.Attached
import Upq.SharpStep

/-! # Separation of the contraction factors from the polynomial factors -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace ComplexConjugate
namespace Upq.Hermitian
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {d n : ℕ} {H : Module.End ℂ V}
namespace Fusion
variable {J : Fin d → Fin d → Module.End ℂ V} {B : Fin d → ℝ → Module.End ℂ V}
    {E : Fin d → Module.End ℂ V} {i j k : Fin d} {u : ℝ}

def diagonal (E : Fin d → Module.End ℂ V) (u : ℝ) (i : Fin d) :=
  correction E i (u+i.val)

namespace Contractions
variable (c : Contractions n J B E)
include c

theorem pass_list (i : Fin d) (l : List (Fin d)) (hi : i ∉ l) (u : ℝ) (v : V) :
    B i i.val ((l.map (diagonal E u)).prod v) =
    (l.map (diagonal E u)).prod (B i i.val v) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hi
    rw [List.map_cons,List.prod_cons,Module.End.mul_apply,Module.End.mul_apply,
      diagonal,c.pass (Ne.symm hi.1),ih hi.2]

theorem separate_list (l : List (Fin d)) (hn : l.Nodup) (u : ℝ) (v : V) :
    (l.map fun i ↦ attached E B u i i.val).prod v =
    (l.map (diagonal E u)).prod ((l.map fun i ↦ B i i.val).prod v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply]
    rw [ih hl,attached,Module.End.mul_apply,c.pass_list i _ hi]
    rfl

theorem separate (u : ℝ) (v : V) :
    products (attached E B u) v =
    ((List.finRange d).map (diagonal E u)).prod (products B v) := by
  simp only [products,List.ofFn_eq_map]
  exact c.separate_list _ (List.nodup_finRange _) u v

end Contractions
end Fusion
end Upq.Hermitian
