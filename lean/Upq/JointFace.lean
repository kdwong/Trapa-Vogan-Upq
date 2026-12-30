import Upq.MiddleFace

/-! # The highest face of the two commuting compact factors -/

noncomputable section
open LinearMap
namespace Upq.Angular
variable {n a b : ℕ} {S : Sides n a b} {L : Space a} {N : Space b} {M : Space (n+1)}
    {δ : Weight a} {η : Weight b} {c : ℤ}

/-- The left action is the contragredient in the reversed interval.
The image lies on the face on which all three sets of cross raisings vanish. -/
structure JointFace (S : Sides n a b) (L : Space a) (N : Space b) (M : Space (n+1))
    (c : ℤ) where
  f : L.V →ₗ[ℂ] N.V →ₗ[ℂ] M.V
  left : ∀ i j u v, M.E (S.l i) (S.l j) (f u v) = -f (L.E j i u) v
  right : ∀ k l u v, M.E (S.r k) (S.r l) (f u v) = f u (N.E k l v)
  mem : ∀ u v, f u v ∈ S.face M c

namespace JointFace

theorem into (hl : L.Simple δ) (hn : N.Simple η)
    (f : L.V →ₗ[ℂ] N.V →ₗ[ℂ] M.V)
    (hf : ∀ i j u v, (M.transposed S.l).E i j (f u v) = f (L.E i j u) v)
    (hg : ∀ k l u v, (M.subrank S.r).E k l (f u v) = f u (N.E k l v))
    {x : L.V} {y : N.V} (hx : x ≠ 0) (hy : y ≠ 0) {P : Submodule ℂ M.V}
    (hp : (M.transposed S.l).Stable P) (hq : (M.subrank S.r).Stable P)
    (he : f x y ∈ P) : ∀ u v, f u v ∈ P := by
  intro u v
  exact hl.stable_image (f.flip v) (fun i j z ↦ hf i j z v) hp hx
    (hn.stable_image (f x) (fun i j z ↦ hg i j x z) hq hy he v) u

theorem of_highest (hl : L.Simple δ) (hn : N.Simple η) (hm : M.Rational)
    {w : M.V} (hw : w ≠ 0) (hw' : w ∈ S.face M c)
    (h₁ : w ∈ (M.transposed S.l).weight δ) (h₂ : w ∈ (M.subrank S.r).weight η)
    (hk : ∀ i j, i < j → M.E i j w = 0) :
    ∃ F : JointFace S L N M c, ∃ u v, F.f u v = w := by
  obtain ⟨f,u,hu⟩ := Space.External.highestCopy hl (hm.transposed S.l_anti.injective) h₁ hw
    (fun i j hij ↦ by
      change -M.E (S.l j) (S.l i) w = 0
      rw [hk _ _ (S.l_anti hij),neg_zero])
  obtain ⟨g,v,hv⟩ := Space.External.highestCopy hn (hm.subrank S.r_mono.injective) h₂ hw
    (fun i j hij ↦ hk _ _ (S.r_mono hij))
  have hu' : u ≠ 0 := by intro e; exact hw (by rw [← hu,e,map_zero])
  have hv' : v ≠ 0 := by intro e; exact hw (by rw [← hv,e,map_zero])
  obtain ⟨p,hp,hf,hg⟩ := Space.simultaneous_map (E := (M.transposed S.l).E)
    (T := (M.subrank S.r).E) hl hn (fun i j k l z ↦ by
      change -M.E (S.l j) (S.l i) (M.E (S.r k) (S.r l) z) =
        M.E (S.r k) (S.r l) (-M.E (S.l j) (S.l i) z)
      rw [hm.separate (S.lr i k).ne (S.lr j l).ne,map_neg])
    (fun ij w ↦ (f.equiv ij.1 ij.2 w).symm) (fun ij w ↦ (g.equiv ij.1 ij.2 w).symm)
    hu' hv' (hu.trans hv.symm)
  have ep := hp.trans hu
  refine ⟨⟨p,?_,hg,into hl hn p hf hg hu' hv' (S.face_left hm c) (S.face_right hm c)
    (ep.symm ▸ hw')⟩,u,v,ep⟩
  intro i j x y
  exact neg_eq_iff_eq_neg.mp (hf j i x y)

end JointFace
end Upq.Angular
