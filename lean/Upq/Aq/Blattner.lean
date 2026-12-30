import Upq.Aq.CompactRows
import Upq.CompactModule
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.MonoidAlgebra.Lift

/-! # Compact characters with integral Weyl shifts -/

noncomputable section
open Finset Equiv
open scoped Classical
namespace Upq.Aq.Blattner
variable {p q n : ℕ}

abbrev Weight (p q : ℕ) := (Fin p → ℤ) × (Fin q → ℤ)
abbrev Formal (p q : ℕ) := AddMonoidAlgebra ℤ (Weight p q)

structure Groups (p q : ℕ) where
  first : Fin p → ℕ
  second : Fin q → ℕ

def full (p q : ℕ) : Groups p q := ⟨fun _ ↦ 0,fun _ ↦ 0⟩

def ordered (a : Fin n → ℕ) (x : Fin n → ℤ) : Prop :=
  ∀ i j, i < j → a i = a j → x j ≤ x i

def Dominant (H : Groups p q) (x : Weight p q) : Prop :=
  ordered H.first x.1 ∧ ordered H.second x.2

def dot (x : Fin n → ℤ) (σ : Perm (Fin n)) (i : Fin n) :=
  x (σ i) + i.val - (σ i).val

theorem dot_one (x : Fin n → ℤ) : dot x 1 = x := by
  funext i
  simp [dot]

/-- Reduction of the compact Weyl sum when only the identity can contribute. -/
theorem identity_sum {T : Perm (Fin p) → Perm (Fin q) → ℤ}
    (hz : ∀ σ τ, ¬(σ = 1 ∧ τ = 1) → T σ τ = 0) :
    (∑ σ, ∑ τ, T σ τ) = T 1 1 := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_eq_single (1,1) fun z h ↦ hz z.1 z.2 (fun e ↦ h (Prod.ext e.1 e.2))

def fixes (a : Fin n → ℕ) (σ : Perm (Fin n)) : Prop := ∀ i, a (σ i) = a i

theorem unique {a : Fin n → ℕ} {x : Fin n → ℤ} {σ : Perm (Fin n)}
    (hx : ordered a x) (hf : fixes a σ) (hy : ordered a (dot x σ)) : σ = 1 := by
  apply Equiv.ext
  intro k
  let S := {i // a i = a k}
  let f : S → S := fun i ↦ ⟨σ i,(hf _).trans i.property⟩
  have h : StrictMono f := by
    intro i j hij
    change σ i < σ j
    by_contra! he
    rcases he.eq_or_lt with h|h
    · exact hij.ne (Subtype.ext (σ.injective h.symm))
    have hr := hx _ _ h (by rw [hf,hf,i.property,j.property])
    have hs := hy i j hij (i.property.trans j.property.symm)
    change i.val < j.val at hij
    unfold dot at hs
    omega
  exact congrArg Subtype.val (congrFun h.eq_id ⟨k,rfl⟩)

def exp (x : Weight p q) : Formal p q := AddMonoidAlgebra.single x 1

def factor {n : ℕ} (e : (Fin n → ℤ) → Weight p q) (u : Fin n × Fin n) :=
  1 - exp (e (Angular.box u.2 - Angular.box u.1))

def roots (n : ℕ) := univ.filter (fun u : Fin n × Fin n ↦ u.1 < u.2)

def denominator (H : Groups p q) :=
  (∏ u ∈ roots p with H.first u.1 = H.first u.2, factor (q := q) (fun a ↦ (a,0)) u) *
  (∏ u ∈ roots q with H.second u.1 = H.second u.2, factor (p := p) (fun b ↦ (0,b)) u)

/-- Alternating exterior character of the dual compact nilradical. -/
def exterior (H : Groups p q) :=
  (∏ u ∈ roots p with H.first u.1 ≠ H.first u.2, factor (q := q) (fun a ↦ (a,0)) u) *
  (∏ u ∈ roots q with H.second u.1 ≠ H.second u.2, factor (p := p) (fun b ↦ (0,b)) u)

theorem product (H : Groups p q) : exterior H * denominator H = denominator (full p q) := by
  rw [mul_comm,denominator,exterior,mul_mul_mul_comm]
  simp only [ne_eq,prod_filter_mul_prod_filter_not]
  simp [denominator,full]

def numerator (H : Groups p q) (x : Weight p q) : Formal p q :=
  ∑ σ : Perm (Fin p), ∑ τ : Perm (Fin q),
    if fixes H.first σ ∧ fixes H.second τ then
      ((σ.sign:ℤ) * (τ.sign:ℤ)) • exp (dot x.1 σ,dot x.2 τ)
    else 0

/-- The Weyl character formula on the compact Levi, in the group algebra
of integral weights. For consecutive groups the full shift differs from
the corresponding Levi shift by constants on the groups. -/
def Character (H : Groups p q) (x : Weight p q) (V : Formal p q) : Prop :=
  Dominant H x ∧ V * denominator H = numerator H x

section
/-! ## Coefficient extraction with the compact Levi denominator -/

variable {H : Groups p q} {x : Weight p q}

def pairing (m : Weight p q → ℕ) : Formal p q →+ ℤ :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id ℤ) (fun u ↦ (m u.toAdd : ℤ))

@[simp] theorem pairing_exp (m : Weight p q → ℕ) (x : Weight p q) :
    pairing m (exp x) = (m x:ℤ) := by
  simp [pairing,exp,AddMonoidAlgebra.liftNC_single]

def Supported (H : Groups p q) (m : Weight p q → ℕ) : Prop :=
  ∀ z, m z ≠ 0 → Dominant H z

theorem on_levi {m : Weight p q → ℕ} (hm : Supported H m) (hx : Dominant H x) :
    pairing m (numerator H x) = (m x:ℤ) := by
  let T := fun (σ : Perm (Fin p)) (τ : Perm (Fin q)) ↦
    if fixes H.first σ ∧ fixes H.second τ then
      ((σ.sign:ℤ) * (τ.sign:ℤ)) • exp (dot x.1 σ,dot x.2 τ)
    else 0
  have hz (σ : Perm (Fin p)) (τ : Perm (Fin q)) (h : ¬(σ = 1 ∧ τ = 1)) :
      pairing m (T σ τ) = 0 := by
    unfold T
    split
    · rename_i hσ
      have h₀ : m (dot x.1 σ,dot x.2 τ) = 0 := by
        by_contra hn
        have hd := hm _ hn
        exact h ⟨unique hx.1 hσ.1 hd.1,unique hx.2 hσ.2 hd.2⟩
      rw [map_zsmul,pairing_exp,h₀,Nat.cast_zero,smul_zero]
    exact map_zero _
  change pairing m (∑ σ, ∑ τ, T σ τ) = _
  simp only [map_sum]
  rw [identity_sum hz]
  simp [T,fixes,dot_one]

def alternating (x : Weight p q) (m : Weight p q → ℕ) : ℤ :=
  ∑ σ : Perm (Fin p), ∑ τ : Perm (Fin q),
    (σ.sign:ℤ) * (τ.sign:ℤ) * (m (dot x.1 σ,dot x.2 τ):ℤ)

theorem on_compact (m : Weight p q → ℕ) (x : Weight p q) :
    pairing m (numerator (full p q) x) = alternating x m := by
  have hf : ∀ {n : ℕ} (σ : Perm (Fin n)), fixes (fun _ ↦ 0) σ := fun _ _ ↦ rfl
  simp only [numerator,alternating,full,hf,and_self,ite_true,map_sum,map_zsmul,pairing_exp]
  simp
end

section
/-! ## From the compact Euler pairing to the generalized Blattner formula

Let B be the tensor product of the inducing representation with the
determinant and symmetric algebra of the noncompact nilradical. Only
finitely many compact Levi types of B can contribute. The finite test
is the restriction of the ambient compact type tensored with the
alternating exterior algebra of the dual compact nilradical. -/

variable {H : Groups p q} {x : Weight p q} {m : Weight p q → ℕ} {d : ℤ}

/-- The right hand side of Knapp–Vogan (5.108a), after cancellation
of the compact symmetric and exterior powers. The coefficients c of
the finite test are signed multiplicities. -/
def EulerPairing (H : Groups p q) (x : Weight p q) (m : Weight p q → ℕ) (d : ℤ) : Prop :=
  ∃ V : Formal p q, Character (full p q) x V ∧
    ∃ (n : ℕ) (u : Fin n → Weight p q) (Z : Fin n → Formal p q) (c : Fin n → ℤ),
      (∀ i, Character H (u i) (Z i)) ∧
      V * exterior H = ∑ i, c i • Z i ∧ d = ∑ i, c i * (m (u i):ℤ)

theorem EulerPairing.levi_expansion (h : EulerPairing H x m d) :
    ∃ (n : ℕ) (u : Fin n → Weight p q) (c : Fin n → ℤ),
      (∀ i, Dominant H (u i)) ∧
      numerator (full p q) x = ∑ i, c i • numerator H (u i) ∧ d = ∑ i, c i * (m (u i):ℤ) := by
  obtain ⟨V,hV,n,u,Z,c,hZ,hc,hd⟩ := h
  refine ⟨n,u,c,fun i ↦ (hZ i).1,?_,hd⟩
  rw [← hV.2,← product H,← mul_assoc,hc,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,(hZ i).2]

/-- Formula (115), with zero multiplicity assigned to weights
that are not dominant on the compact Levi. -/
theorem EulerPairing.blattner (h : EulerPairing H x m d) (hm : Supported H m) :
    d = alternating x m := by
  obtain ⟨n,u,c,hu,hc,hd⟩ := h.levi_expansion
  rw [← on_compact,hc,map_sum,hd]
  apply sum_congr rfl
  intro i _
  rw [map_zsmul,on_levi hm (hu i)]
  simp
end

end Upq.Aq.Blattner

end
