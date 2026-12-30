import Upq.Aq.Coefficients

/-! # Composition and inversion of the shifts in (112) -/

noncomputable section
namespace Upq.Aq.Coeff
variable {q : ℕ} {A B C : Coeff q} {s t r : ℝ}

namespace Change

def refl (A : Coeff q) : A.Change A 0 where
  e := LinearEquiv.refl _ _
  lower := by simp
  poly := by simp

def trans (f : A.Change B s) (g : B.Change C t) : A.Change C (s+t) where
  e := f.e.trans g.e
  lower := by
    intro i j x
    simp only [LinearEquiv.trans_apply,g.lower,f.lower,map_add,map_smul,Complex.ofReal_add]
    split <;> module
  poly := by
    intro z i j x
    rw [← add_assoc,LinearEquiv.trans_apply,g.poly,f.poly]
    rfl

def symm (f : A.Change B s) : B.Change A (-s) where
  e := f.e.symm
  lower := by
    intro i j y
    apply f.e.injective
    rw [map_add,map_smul,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    have h := f.lower i j (f.e.symm y)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h,Complex.ofReal_neg]
    split <;> module
  poly := by
    intro z i j y
    apply f.e.injective
    rw [← f.poly,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,neg_add_cancel_right]

def cast (f : A.Change B s) (h : s = t) : A.Change B t := h ▸ f

def comp (f : A.Change B s) (g : B.Change C t) (h : s+t = r) :
    A.Change C r := (f.trans g).cast h

def cancel (f : A.Change C s) (g : B.Change C s) : A.Change B 0 :=
  f.comp g.symm (add_neg_cancel _)

theorem lower_zero (f : A.Change B 0) (i j : Fin q) (x : A.V) :
    B.D i j (f.e x) = f.e (A.D i j x) := by simpa using f.lower i j x

theorem poly_zero (f : A.Change B 0) (z : ℝ) (i j : Fin q) (x : A.V) :
    B.P z i j (f.e x) = f.e (A.P z i j x) := by simpa using f.poly z i j x

theorem nontrivial (f : A.Change B s) (h : Nontrivial A.V) : Nontrivial B.V :=
  f.e.injective.nontrivial

theorem stable (f : A.Change B s) {S : Submodule ℂ B.V} (hs : B.Stable S) :
    A.Stable (S.comap f.e.toLinearMap) := by
  constructor
  · intro i j x hx
    change f.e _ ∈ S
    have h := hs.1 i j (f.e x) hx
    rw [f.lower] at h
    exact (S.add_mem_iff_left (S.smul_mem _ (show f.e x ∈ S from hx))).mp h
  · intro z i j x hx
    change f.e _ ∈ S
    rw [← f.poly]
    exact hs.2 _ _ _ _ hx

theorem simple (f : A.Change B s) (h : A.Simple) : B.Simple := by
  refine ⟨f.nontrivial h.1,?_⟩
  intro S hs hn
  have hne : S.comap f.e.toLinearMap ≠ ⊥ := by
    obtain ⟨y,hy,hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    obtain ⟨x,rfl⟩ := f.e.surjective y
    intro he
    have hx : x ∈ S.comap f.e.toLinearMap := hy
    rw [he] at hx
    exact hy' (by rw [show x = 0 by simpa using hx,map_zero])
  have he := h.2 _ (f.stable hs) hne
  refine top_unique ?_
  intro y _
  obtain ⟨x,rfl⟩ := f.e.surjective y
  change x ∈ S.comap f.e.toLinearMap
  rw [he]
  exact Submodule.mem_top

end Change
end Upq.Aq.Coeff
