import Upq.Aq.InitialMetric
import Upq.Aq.ShiftPicture
import Upq.PeelPosition

/-! # Equivariant maps on the coefficient space of an exterior product -/

noncomputable section
open LinearMap Finset Equiv
open scoped InnerProductSpace
namespace Upq.Angular
open Space
variable {n d : ℕ} {A B : Order n} {L M : Space n} {D R : Rows}
  {u v γ : Weight n} {t z : ℝ} {a b : ℤ}

namespace Space
variable {x : (L.power d).V} (f : L.V →ₗ[ℂ] M.V)
variable (hf : ∀ i j x, M.E i j (f x) = f (L.E i j x))

def powerMap : (d : ℕ) → (L.power d).V →ₗ[ℂ] (M.power d).V
  | 0 => f
  | d+1 => (L.power d).tensorMap (M.power d) (powerMap d)

theorem power_entry (I : Indices d n) (x : (L.power d).V) :
    M.entry I (powerMap (L := L) (M := M) f d x) = f (L.entry I x) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [M.entry_next,L.entry_next,powerMap,tensor_component,ih]

theorem power_shuffle (σ : Perm (Fin d)) (x : (L.power d).V) :
    M.shuffle σ (powerMap (L := L) (M := M) f d x) =
      powerMap (L := L) (M := M) f d (L.shuffle σ x) := by
  apply M.entries_ext
  intro i
  rw [entry_shuffle,power_entry,power_entry,entry_shuffle]

theorem power_theta (I : Indices d n) (v : L.V) :
    powerMap (L := L) (M := M) f d (L.theta I v) = M.theta I (f v) := by
  apply M.entries_ext
  intro i
  rw [power_entry,theta_entry,theta_entry,map_smul]

theorem power_signed (hs : L.Signed (d := d) (-1) x) :
    M.Signed (d := d) (-1) (powerMap (L := L) (M := M) f d x) := by
  intro i j hij
  rw [power_shuffle,← map_smul,hs _ _ hij]

theorem power_adjoint (x : (L.power d).V) (y : (M.power d).V) :
    ⟪y,powerMap (L := L) (M := M) f d x⟫_ℂ =
      ⟪powerMap (L := M) (M := L) (adjoint f) d y,x⟫_ℂ := by
  rw [L.power_inner,M.power_inner]
  apply sum_congr rfl
  intro i _
  rw [power_entry,power_entry,adjoint_inner_left]

include hf
theorem power_equiv (d : ℕ) (i j) (x : (L.power d).V) :
    (M.power d).E i j (powerMap (L := L) (M := M) f d x) =
      powerMap (L := L) (M := M) f d ((L.power d).E i j x) := by
  apply M.entries_ext
  intro a
  rw [entry_unit,power_entry,power_entry,entry_unit,hf,map_add,map_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  split
  · rw [power_entry]
  · rw [map_zero]

theorem power_position (A : Order n) (i : Fin (d+1)) (z : ℝ) (x : (L.power (d+1)).V) :
    A.position M i z (powerMap (L := L) (M := M) f (d+1) x) =
    powerMap (L := L) (M := M) f (d+1) (A.position L i z x) := by
  rw [Order.position,Order.position,Module.End.mul_apply,Module.End.mul_apply,
    Module.End.mul_apply,Module.End.mul_apply,power_shuffle,← power_shuffle f (swap 0 i) (A.P (L.power d) z _)]
  exact congrArg (M.shuffle (swap 0 i)) (tensor_polynomial _ (power_equiv f hf d) A z _)

theorem power_fused (A : Order n) (z ε : ℝ) (x : (L.power d).V) :
    A.fused M z ε d (powerMap (L := L) (M := M) f d x) =
    powerMap (L := L) (M := M) f d (A.fused L z ε d x) := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [Order.fused,Order.fused]
    exact (Order.map_prod_apply _ (fun i y ↦ (power_position f hf A i (z+ε*i.val) y).symm) x).symm

theorem minus_equiv (i j) (x : L.V) :
    M.minus.E i j (f x) = f (L.minus.E i j x) := by
  rw [twist_apply,twist_apply,hf,map_add,map_smul]

end Space

/-! ## Naturality of the exterior comparison -/

namespace Order.Shift
variable {S : Shift A B a d} {x y : (L.source d).V} {v w : L.V} {c : ℝ}

variable (hl : L.Rational) (hm : M.Rational) (f : L.V →ₗ[ℂ] M.V)
    (hf : ∀ i j x, M.E i j (f x) = f (L.E i j x))
include hl hm hf

theorem Linked.map (h : S.Linked L x v) :
    S.Linked M (powerMap (L := L.minus) (M := M.minus) f d x) (f v) := by
  have hg := minus_equiv f hf
  have hq := power_equiv (L := L.minus) (M := M.minus) f hg d
  have hl' := (hl.twist (-1)).power d
  have hm' := (hm.twist (-1)).power d
  refine ⟨.natural hl' hm' _ hq h.source,power_signed (L := L.minus) (M := M.minus) f h.signed,.natural hl hm f hf h.target,?_⟩
  rw [power_fused (L := L.minus) (M := M.minus) f hg,S.X.natural hl' hm' _ hq,h.same,power_theta,S.Y.natural hl hm f hf]

theorem compare_map (hv : v ∈ S.comparison L c) : f v ∈ S.comparison M c := by
  obtain ⟨x,hx,he⟩ := hv
  refine ⟨_,hx.map hl hm f hf,?_⟩
  intro y w h
  have hd := hl.adjoint_equiv hm hf
  have hg := minus_equiv (adjoint f) hd
  rw [power_adjoint,form_apply,← opposition_map ((hm.twist (-1)).power d) ((hl.twist (-1)).power d)
    _ (power_equiv (L := M.minus) (M := L.minus) (adjoint f) hg d),
    ← power_fused (L := M.minus) (M := L.minus) (adjoint f) hg,← form_apply,he _ _ (h.map hm hl _ hd),
    opposition_map hm hl _ hd,adjoint_inner_left]

end Order.Shift

namespace Order.Shift
variable (S : Shift A B a d) (ha : A.Presents D) (hb : B.Presents R)
    (hp : Opposition.positive D) (ht : Opposition.polynomial D a)
include ha hb hp ht

theorem normalize :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Space n, U.Simple B.γ → U.weight B.γ ≤ S.comparison U c := by
  obtain ⟨V,hV⟩ := Space.External.simple hb.2.1
  obtain ⟨c,hc,w,hw,hn,he⟩ := S.initial ha hp ht hV hb
  refine ⟨c,hc,?_⟩
  intro U hU v hv
  by_cases hv₀ : v = 0
  · rw [hv₀]; exact Submodule.zero_mem _
  obtain ⟨e,u,rfl⟩ := Space.External.highestCopy hV hU.rational hv hv₀ (hU.kill_highest hv)
  have hu : u ∈ V.weight B.γ := by
    intro i
    apply e.injective
    rw [← e.equiv,hv,map_smul]
  obtain ⟨z,rfl⟩ := hV.highest_multiple hw hn hu
  exact compare_map hV.rational hU.rational _ e.equiv (Submodule.smul_mem _ z he)

end Order.Shift

/-! ## Moving an extra defining factor past an exterior power -/

namespace Space
variable {x y : (L.source (d+1)).V} {w : (L.defining.source d).V}

def rotateExtra (L : Space n) (d : ℕ) : (L.source (d+1)).V →ₗ[ℂ] (L.defining.source d).V :=
  L.minus.peel L.defining.minus LinearMap.id d

def restoreExtra (L : Space n) (d : ℕ) : (L.defining.source d).V →ₗ[ℂ] (L.source (d+1)).V :=
  L.minus.fill (fun I : Indices (d+1) n ↦ L.component (I 0) ∘ₗ L.defining.minus.entry (Fin.tail I))

theorem rotateExtra_entry (L : Space n) (I : Indices d n) (x : (L.source (d+1)).V) :
    L.defining.minus.entry I (L.rotateExtra d x) = L.minus.column I x :=
  L.minus.peel_entry L.defining.minus LinearMap.id I x

theorem rotateExtra_component (L : Space n) (I : Indices d n) (p : Fin n) (x : (L.source (d+1)).V) :
    L.component p (L.defining.minus.entry I (L.rotateExtra d x)) =
      L.minus.entry I ((L.source d).component p x) := by
  rw [L.rotateExtra_entry,← L.minus.entry_cons]
  rfl

theorem restoreExtra_entry (L : Space n) (I : Indices d n) (p : Fin n)
    (w : (L.defining.source d).V) :
    L.minus.entry I ((L.source d).component p (L.restoreExtra d w)) =
      L.component p (L.defining.minus.entry I w) := by
  rw [← L.minus.entry_cons,restoreExtra,L.minus.entry_fill,comp_apply,Fin.cons_zero,Fin.tail_cons]

@[simp] theorem rotate_restore (L : Space n) (d : ℕ) (w : (L.defining.source d).V) :
    L.rotateExtra d (L.restoreExtra d w) = w := by
  apply L.defining.minus.entries_ext
  intro I
  exact L.bundle_ext fun p ↦ by rw [rotateExtra_component,restoreExtra_entry]

@[simp] theorem restore_rotate (L : Space n) (d : ℕ) (x : (L.source (d+1)).V) :
    L.restoreExtra d (L.rotateExtra d x) = x := by
  apply (L.source d).bundle_ext
  intro p
  exact L.minus.entries_ext fun I ↦ by rw [restoreExtra_entry,rotateExtra_component]

theorem rotate_injective (L : Space n) (d : ℕ) : Function.Injective (L.rotateExtra d) :=
  Function.LeftInverse.injective (L.restore_rotate d)

theorem rotate_equiv (L : Space n) (d : ℕ) (i j) (x : (L.source (d+1)).V) :
    (L.defining.source d).E i j (L.rotateExtra d x) = L.rotateExtra d ((L.source (d+1)).E i j x) :=
  L.minus.peel_equiv L.defining.minus LinearMap.id
    (fun i j v ↦ (Aq.define_twist L (-1) i j v).symm) _ _ _ _

theorem restore_equiv (L : Space n) (d : ℕ) (i j) (w : (L.defining.source d).V) :
    (L.source (d+1)).E i j (L.restoreExtra d w) =
    L.restoreExtra d ((L.defining.source d).E i j w) := by
  apply L.rotate_injective d
  rw [← L.rotate_equiv,L.rotate_restore,L.rotate_restore]

theorem rotate_inner (L : Space n) (d : ℕ) (x y : (L.source (d+1)).V) :
    ⟪L.rotateExtra d x,L.rotateExtra d y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [L.defining.minus.power_inner,(L.source d).bundle_inner]
  simp_rw [L.bundle_inner,L.rotateExtra_component, L.minus.power_inner]
  rw [sum_comm]

theorem rotate_signed : L.defining.minus.Signed (d := d) (-1) (L.rotateExtra d x) ↔
    L.minus.TailAlt d x := by
  have he (i j : Fin d) : L.rotateExtra d (L.minus.shuffle (swap i.succ j.succ) x) =
      L.defining.minus.shuffle (swap i j) (L.rotateExtra d x) :=
    L.minus.peel_swap L.defining.minus LinearMap.id _ _ _
  constructor
  · intro h i j hij
    apply L.rotate_injective d
    rw [he,h.negated hij,map_neg]
  · intro h i j hij
    rw [← he,h i j hij,map_neg]
    simp

theorem rotate_theta (L : Space n) (I : Indices d n) (v : L.Bundle) :
    L.rotateExtra d (L.tensorMap (L.source d) (L.minus.theta I) v) =
    L.defining.minus.theta I v := by
  apply L.defining.minus.entries_ext
  intro J
  apply L.bundle_ext
  intro p
  rw [rotateExtra_component,tensor_component,theta_entry,theta_entry,map_smul]

end Space

end Upq.Angular

end
