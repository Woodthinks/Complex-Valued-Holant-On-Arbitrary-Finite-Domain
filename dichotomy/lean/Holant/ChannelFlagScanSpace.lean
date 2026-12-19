import Holant.ChannelFlagScanSupport

/-!
# Endomorphisms and maps on endomorphisms in a moving frame
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace ReplayOp

open Matrix Finset Controlled Link
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

abbrev Op (K X : Type) := Matrix X X K

structure View (K X : Type) [Field K] [Fintype X] [DecidableEq X] where
  g : (Matrix X X K)ˣ
  w : X → ℝ

def layer (G : View K X) (r : ℝ) : Submodule K (Op K X) where
  carrier := {A | Bound G.w G.w r (conj G.g A)}
  zero_mem' := by simp [Bound,conj]
  add_mem' := by
    intro A B ha hb
    change Bound _ _ _ _
    rw [show conj G.g (A+B) = conj G.g A + conj G.g B by simp [conj,mul_add,add_mul]]
    intro i j e
    by_cases h : conj G.g A i j = 0
    · exact hb i j (by simpa [h] using e)
    exact ha i j h
  smul_mem' := by
    intro c A h
    change Bound _ _ _ _
    rw [show conj G.g (c • A) = c • conj G.g A by simp [conj]]
    exact Bound.smul h c

def Stable (G : View K X) (A : Op K X) := A ∈ layer G 0

def Carries (G : View K X) (H : View K Y) (F : Op K X → Op K Y) :=
  ∀ r, ∀ A ∈ layer G r, F A ∈ layer H r

variable {G : View K X} {H : View K Y} {I : View K Z} {A B P : Op K X}
  {r s : ℝ} {F : Op K X → Op K Y} {T : Op K Y → Op K Z}

theorem bound (h : A ∈ layer G r) : Bound G.w G.w r (conj G.g A) := h

theorem stable : Stable G A ↔ Down G.w G.w (conj G.g A) := bound_zero

theorem unit (G : View K X) : Stable G 1 := by
  rw [stable,conj,mul_one,G.g.val_inv]
  exact (near_one _).1

theorem mul (ha : A ∈ layer G r) (hb : B ∈ layer G s) : A*B ∈ layer G (r+s) := by
  change Bound _ _ _ _
  rw [Controlled.conj_mul]
  exact (bound ha).mul (bound hb)

theorem Stable.mul (ha : Stable G A) (hb : Stable G B) : Stable G (A*B) := by
  rw [stable,Controlled.conj_mul]
  exact (stable.mp ha).mul (stable.mp hb)

theorem Stable.left (ha : Stable G A) : Carries G G (fun M => A*M) := by
  intro r M h
  exact zero_add r ▸ ReplayOp.mul (show A ∈ layer G 0 from ha) h

theorem Stable.right (ha : Stable G A) : Carries G G (fun M => M*A) := by
  intro r M h
  exact add_zero r ▸ ReplayOp.mul h (show A ∈ layer G 0 from ha)

theorem Stable.pinv (ha : Stable G A) (hp : P*A = A) (hl : B*A = P)
    (hr : A*B = P) (hf : P*B = B) : Stable G P ∧ Stable G B := by
  have hi := inverse (T := LinearMap.mulLeft K A) (P := fun M => P*M)
    (B := fun M => B*M) (U := layer G 0) (ha.left 0)
    (fun M => by change P * (A * M) = A * M; rw [← mul_assoc,hp])
    (fun M => by change B * (A * M) = P * M; rw [← mul_assoc,hl])
    (fun M => by change A * (B * M) = P * M; rw [← mul_assoc,hr])
    (fun M => by rw [← mul_assoc,hf])
  exact ⟨by simpa [Stable] using hi.1 1 (unit G),by simpa [Stable] using hi.2 1 (unit G)⟩

theorem Carries.comp (ht : Carries H I T) (hf : Carries G H F) :
    Carries G I (T ∘ F) := fun r _ h => ht r _ (hf r _ h)

theorem Carries.apply (hf : Carries G H F) (ha : Stable G A) :
    Stable H (F A) := hf _ _ ha

theorem Carries.support {T : Op K X →ₗ[K] Op K X} {P : Op K X → Op K X}
    (ht : Carries G G T) (h₂ : ∀ x, P (T x) = T x)
    (hi : ∀ x y, T x = T y → P x = P y) : Carries G G P :=
  fun r => ReplayOp.support (T := T) (ht r) h₂ hi


end ReplayOp
end Holant.Channel.Filtration