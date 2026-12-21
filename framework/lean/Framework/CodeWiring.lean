import Framework.DualCode

/-! The boundary code depends only on the wiring and the homogeneous
local codes. The proof permits self-loops and multiple edges. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
noncomputable section
namespace Holant.Framework.BinaryCode
open Matrix
variable {I V E B : Type} {r : I → ℕ} (G : Wiring r V E B)
variable (L : (i : I) → Code (Fin (r i)))

def read (w : Site E B → K) (v : V) (j : Fin (r (G.label v))) := w (G.pin ⟨v,j⟩)

def raw : Code (Site E B) where
  carrier := {w | ∀ v, read G w v ∈ L (G.label v)}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' a b := fun v => Submodule.add_mem _ (a v) (b v)
  smul_mem' a _ b := fun v => Submodule.smul_mem _ a (b v)

def boundary : Code B := trim (raw G L)

theorem member {x : B → K} :
    x ∈ boundary G L ↔ ∃ u, ∀ v, G.port u x v ∈ L (G.label v) :=
  trimmed

variable [Fintype V] [Fintype E] [Fintype B]

theorem split_dot (w y : Site E B → K) :
    w ⬝ᵥ y = ∑ v, read G w v ⬝ᵥ read G y v := by
  unfold dotProduct
  rw [← G.pin.sum_comp (fun p => w p*y p),Fintype.sum_sigma]
  rfl

theorem dual_raw (h : ∀ i, Dual (L i)) : Dual (raw G L) := by
  classical
  intro y
  constructor
  · intro a x b
    rw [split_dot G]
    exact Finset.sum_eq_zero fun v _ => (h _ _).mp (a v) _ (b v)
  intro hy v
  apply (h _ _).mpr
  intro z m
  let u : (w : V) → (Fin (r (G.label w)) → K) := Pi.single v z
  let x : Site E B → K := fun t => (fun a => u a.1 a.2) (G.pin.symm t)
  have e (w : V) : read G x w = u w := by
    funext j
    exact congrArg (fun a : Σ w, Fin (r (G.label w)) => u a.1 a.2)
      (G.pin.symm_apply_apply ⟨w,j⟩)
  have q : x ∈ raw G L := by
    intro w
    rw [e]
    by_cases b : w=v
    · subst w; simpa only [u,Pi.single_eq_same] using m
    · rw [show u w=0 by simp [u,b]]
      exact Submodule.zero_mem _
  have a := hy x q
  rw [split_dot G,Finset.sum_eq_single_of_mem v (Finset.mem_univ v),e,
    show u v=z by simp [u]] at a
  · exact a
  · intro w _ b
    rw [e,show u w=0 by simp [u,b],zero_dotProduct]

theorem dual_boundary (h : ∀ i, Dual (L i)) : Dual (boundary G L) :=
  (dual_raw G L h).boundary

end Holant.Framework.BinaryCode
