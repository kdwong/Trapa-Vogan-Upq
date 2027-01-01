import Upq.Aq.HalfModulus
import Upq.Aq.RealPermutation
import Upq.CompactExistence
import SharedGK.Subquotients.Subobjects

/-! # Normalized real induction with arbitrary continuous characters -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

variable {M N : Representations.{0} G.pair} {γ : Weight q} {ν : Fin q → ℝ}

namespace Fibre
/-- The differential of the character (z/|z|)^r |z|^t, including
the half-density on the two isotropic lines. -/
def eigenvalue (h : ℕ) (σ : Perm (Fin q)) (r : Weight q) (t : Fin q → ℝ) (i : Pos q) : ℝ :=
  Sum.elim (fun k ↦ ((r k : ℝ) + t k)/2) (fun k ↦ ((r k : ℝ) - t k)/2) i +
    Axial.halfModulus (h := h) σ (.inl i)

/-- The nilradical acts trivially, the unpaired axes through L. -/
def principal (σ : Perm (Fin q)) (r : Weight q) (t : Fin q → ℝ) (L : Space h) :
    Units q h L.V
  | .inl i, .inl j => if i = j then (eigenvalue h σ r t i : ℂ) • LinearMap.id else 0
  | .inr i, .inr j => L.E i j
  | _, _ => 0

variable (a : Axial p q h) (γ : Weight q) (ν : Fin q → ℝ) (σ : Perm (Fin q))

include a

theorem holomorphic (i : Fin q) :
    eigenvalue h σ γ (2 • ν) (.inl i) = Axes.hol γ ν σ p i := by
  rw [eigenvalue,a.pos_modulus σ i]
  simp only [Sum.elim_inl,Axes.hol,Pi.smul_apply,two_smul]
  ring

theorem antiholomorphic (i : Fin q) :
    eigenvalue h σ γ (2 • ν) (.inr i) = Axes.anti γ ν σ p i := by
  rw [eigenvalue,a.neg_modulus σ i]
  simp only [Sum.elim_inr,Axes.anti,Pi.smul_apply,two_smul]
  ring

theorem paired_action (L : Space h) (i : Fin q) (v : L.V) :
    principal σ γ (2 • ν) L (pos i) (pos i) v + principal σ γ (2 • ν) L (neg i) (neg i) v =
      (γ i : ℂ) • v := by
  simp only [principal,ite_true,LinearMap.smul_apply,LinearMap.id_apply,← add_smul,
    holomorphic a,antiholomorphic a,← Complex.ofReal_add]
  have e : Axes.hol γ ν σ p i + Axes.anti γ ν σ p i = (γ i : ℝ) := by
    unfold Axes.hol Axes.anti
    ring
  rw [e,Complex.ofReal_intCast]

end Fibre

namespace Induced
open Representations
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Units q h V} {a b : Axial p q h}

theorem iso (H : Induced a σ D M) (J : Induced b σ D N) : Nonempty (M ≅ N) := by
  obtain ⟨K⟩ := H.change b
  have idf : Fibre.Map σ D D LinearMap.id := fun _ _ _ _ ↦ rfl
  obtain ⟨φ,hφ⟩ := K.map J idf
  have hs := K.onto J idf.levi (fun _ ↦ rfl) hφ
  refine ⟨isoOfBijective φ ⟨?_,hs⟩⟩
  have hk : Compact.Stable (G.units M) (linearMap φ).ker := by
    intro i j _ v hv
    rw [LinearMap.mem_ker]
    exact ((morphism_intertwines φ).1 _ v).trans (by rw [LinearMap.mem_ker.mp hv,map_zero])
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply K.faithful hk _ hv
  intro w hw
  change K.ev w = 0
  change LinearMap.id.comp K.ev w = 0
  rw [← hφ,LinearMap.comp_apply,LinearMap.mem_ker.mp hw,map_zero]

end Induced
end Upq.Aq.Pf.Isotropic

end
