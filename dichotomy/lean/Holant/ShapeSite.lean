import Holant.ShapeParallel
import Holant.ChannelImage

/-! Substitution at every vertex of a block, and reversal of a full
open diagram using only adjoint access on the generators. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Bundle Holant.Interpolation Matrix
variable {C D W L : Type} {A B E H : Bundle C}
variable [Fintype C] [DecidableEq C] [Fintype D]
variable {S : Set (Gate A D)} {M : Gate B D}

theorem OpenCone.block [Fintype W] (J : Block H B E W L) (T : L → Gate H D)
    (h : ∀ w, OpenCone S H (T (J.label w))) : OpenCone S B (J.value T) := by
  let f (p : ∀ c, W × H.port c ≃ E.port c ⊕ B.port c) : Match (bank H W) (B.join E) :=
    fun c => (p c).trans (Equiv.sumComm _ _)
  have e (p : ∀ c, W × H.port c ≃ E.port c ⊕ B.port c) (x : State B D) (z : State E D) (w : W) :
      Bundle.select (pull (f p) (merge x z)) w = Block.coordinates p z x w := by
    funext c i
    change merge x z c (Equiv.sumComm _ _ (p c (w,i))) = Sum.elim (z c) (x c) (p c (w,i))
    cases p c (w,i) <;> rfl
  have a := ((OpenCone.parallel (T ∘ J.label) h).relabel (f J.entry) (f J.exit)).close
  simpa only [Bundle.close,Bundle.relabel,Bundle.parallel,Matrix.submatrix_apply,
    Matrix.of_apply,Function.comp_apply,e,Block.value] using a

theorem OpenCone.substitute {R : Set (Gate H D)} (u : ∀ G ∈ R, OpenCone S H G)
    (h : OpenCone R B M) : OpenCone S B M := by
  apply cone_mono _ h
  rintro _ ⟨_,⟨W,hW,E,J,hJ,rfl⟩,rfl⟩
  exact OpenCone.block J id (fun w => u _ (hJ w))

theorem Shape.adjoint (h : Shape S B M) (g : ∀ T ∈ S, OpenCone S A Tᴴ) :
    OpenCone S B Mᴴ := by
  obtain ⟨W,hW,E,J,hJ,rfl⟩ := h
  let L : Block A B E W (Gate A D) := ⟨J.label,J.exit,J.entry⟩
  have w : L.value (fun N => Nᴴ) = (J.value id)ᴴ := by
    ext x y
    simp only [L,Block.value,Matrix.conjTranspose_apply,Matrix.of_apply,star_sum,
      star_prod,id_eq]
  rw [← w]
  exact OpenCone.block L _ (fun t => g _ (hJ t))

theorem OpenCone.adjoint (h : OpenCone S B M) (g : ∀ T ∈ S, OpenCone S A Tᴴ) :
    OpenCone S B Mᴴ := by
  apply cone_mono _ (Channel.Register.adjoint_dense h)
  rintro _ ⟨_,⟨N,hN,rfl⟩,rfl⟩
  exact Shape.adjoint hN g

end Holant.Cook.Directed
