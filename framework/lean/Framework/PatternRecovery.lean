import Framework.PatternBits

/-! Two bounded propagations and a duplicate check suffice on connected nonempty inputs. Zero terms need no separate support test. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Incidence
open Realification Matrix Bond Structure

variable {I V E D L : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L]
variable (f : (i : I) → Tensor D (r i))
variable (X Y : Matrix D L ℂ)

variable [DecidableEq V] (p : Template r) (v : V)

def candidates := Finset.univ.image (fun b => recover G p (decode G (discrepancy G p) v b))

omit [DecidableEq E] in
theorem length : (candidates G p v).card ≤ 2 :=
  Finset.card_image_le.trans (by simp)

omit [Fintype L] [DecidableEq E] in
theorem complete (c : Connected G) (b : Covers f X Y p)
    (s : E → Bool) (h : Live G f X Y s) : s ∈ candidates G p v := by
  obtain ⟨x,k,w⟩ := induces G f X Y p b h
  refine Finset.mem_image.mpr ⟨x v,Finset.mem_univ _,?_⟩
  rw [finds _ _ c k,w]

theorem propagate [DecidableEq D] {M : Matrix D D ℂ}
    (q : M*M=M) (u : M*Mᵀ=0) (w : Mᵀ*M=0) (n : 2*M.rank=Fintype.card D)
    (h : X*Yᵀ=M) (c : Connected G) (a : Covers f X Y p) :
    G.eval f Empty.elim=∑ i ∈ candidates G p v, piece G f X Y i :=
  subset G f X Y q u w n h (complete G f X Y p v c a)

end Holant.Framework.Incidence
