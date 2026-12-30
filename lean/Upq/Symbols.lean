import Upq.PrincipalSymbol
import Upq.Generators

/-! # Invariant lifts and principal symbols for matrices of operators -/

noncomputable section
open Finset
namespace Upq
namespace Kernel
variable {p q : ℕ}

theorem Homogeneous.lift {n r : ℕ} {f : Mat p n → ℂ} (hf : Homogeneous r f) :
    ∃ u ∈ PBW.level r, PBW.symbol r u = f := by
  induction hf with
  | constant c => exact ⟨_,PBW.scalar c,funext (PBW.scalar_symbol c)⟩
  | entry i j => exact ⟨_,PBW.unit j i,funext (PBW.unit_symbol j i)⟩
  | zero d => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add _ _ ih ik =>
    obtain ⟨u,hu,eu⟩ := ih
    obtain ⟨v,hv,ev⟩ := ik
    exact ⟨u+v,Submodule.add_mem _ hu hv,by rw [map_add,eu,ev]; rfl⟩
  | mul _ _ ih ik =>
    obtain ⟨u,hu,eu⟩ := ih
    obtain ⟨v,hv,ev⟩ := ik
    exact ⟨u*v,PBW.mul hu hv,funext fun X ↦ by rw [PBW.mul_symbol hu hv,eu,ev]⟩

namespace PBW

/-- An invariant polynomial has a compact-invariant lift. Apply exactness of
invariants to the preceding step of the PBW filtration. -/
theorem symmetrize {n : ℕ} {f : Mat p q → ℂ} (hf : Homogeneous n f) (h : FixedPolynomial f) :
    ∃ u ∈ level n, Centralizes u ∧ symbol n u = f := by
  obtain ⟨u,hu,rfl⟩ := hf.lift
  let N := level (p := p) (q := q) n ⊓ LinearMap.ker (symbol n)
  have hs : Compact.Stable ad N := by
    intro i j _ v hv
    refine ⟨ad_level hv.1 i j, LinearMap.mem_ker.mpr ?_⟩
    funext X
    have hd := equivariant hv.1 i j X
    rw [LinearMap.mem_ker.mp hv.2] at hd
    exact hd.unique (hasDerivAt_const _ _)
  obtain ⟨v, hv, he⟩ := Compact.reynolds (adjointRational p q) N hs u
    (fun i j hij ↦ ⟨ad_level hu i j, LinearMap.mem_ker.mpr (funext fun X ↦
      (equivariant hu i j X).unique (h i j hij X))⟩)
  have hz := LinearMap.mem_ker.mp he.2
  rw [map_sub, sub_eq_zero] at hz
  exact ⟨v,by simpa using (level n).sub_mem hu he.1,hv,hz.symm⟩

def Filtered (n : ℕ) (B : Array p q) : Prop := ∀ i j l k, B i j l k ∈ PBW.level n

def top (n : ℕ) (B : Array p q) (X : Mat p q) : KernelSpace (Index p q) ℂ :=
  fun i j l k ↦ PBW.symbol n (B i j l k) X

theorem exists_filtered (B : Array p q) : ∃ n, PBW.Filtered n B := by
  choose d h using fun u ↦ PBW.exhaustive u
  let g := fun z : (Index p q × Index p q) × (Index p q × Index p q) ↦
    d (B z.1.1 z.1.2 z.2.1 z.2.2)
  refine ⟨univ.sup g, fun i j l k ↦ PBW.mono ?_ (h _)⟩
  exact le_sup (f := g) (mem_univ ((i,j),(l,k)))

variable {B C : Array p q} {m n : ℕ}

theorem Filtered.add (hb : PBW.Filtered n B) (hc : PBW.Filtered n C) :
    PBW.Filtered n (B + C) :=
  fun i j l k ↦ Submodule.add_mem _ (hb i j l k) (hc i j l k)

theorem Filtered.mul (hb : PBW.Filtered n B) (hc : PBW.Filtered m C) :
    PBW.Filtered (n+m) (product B C) := by
  intro i j l k
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.sum_mem _ fun b _ ↦
    PBW.mul (hb i j b a) (hc a b l k)

theorem Filtered.drop (hb : PBW.Filtered (n+1) B) (hc : PBW.Filtered (n+1) C)
    (he : PBW.top (n+1) B = PBW.top (n+1) C) : PBW.Filtered n (B-C) := by
  intro i j l k
  apply PBW.lower (Submodule.sub_mem _ (hb i j l k) (hc i j l k))
  rw [map_sub, sub_eq_zero]
  exact funext fun X ↦ congrArg (fun F ↦ F X i j l k) he

theorem Filtered.eq (hb : PBW.Filtered 0 B) (hc : PBW.Filtered 0 C)
    (he : PBW.top 0 B = PBW.top 0 C) : B = C := by
  funext i j l k
  apply sub_eq_zero.mp
  apply PBW.bottom (Submodule.sub_mem _ (hb i j l k) (hc i j l k))
  rw [map_sub, sub_eq_zero]
  exact funext fun X ↦ congrArg (fun F ↦ F X i j l k) he

theorem Filtered.top_product (hb : PBW.Filtered n B) (hc : PBW.Filtered m C) (X : Mat p q) :
    PBW.top (n+m) (product B C) X = product (PBW.top n B X) (PBW.top m C X) := by
  funext i j l k
  simp only [product, top, map_sum, Finset.sum_apply]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
    PBW.mul_symbol (hb i j b a) (hc a b l k) X

end PBW
end Kernel
end Upq
